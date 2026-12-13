// =============================================================================
// Candidate 101 (`s8s10-cdd101`) -- Sprint 29 Track 29L
// `vk_smoke_test.c`: Zero-Dep Headless Vulkan 1.3 Compute Smoke Harness
// Loads all 3 validated SPIR-V shaders (`l0_rule_bucket_reduce.opt.spv`,
// `ctl_io_warp_agg_ring.opt.spv`, `l1_pure_fplus_oracle.opt.spv`) and runs
// live GPU compute dispatches on the local NVIDIA RTX 4080 Vulkan ICD.
// =============================================================================

#define VK_NO_PROTOTYPES
#include <vulkan/vulkan.h>
#include <windows.h>
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

// =============================================================================
// Host POD Structs (Exact 100% Byte-Offset ABI Parity with GLSL std430 & Rust)
// =============================================================================

typedef struct {
    uint32_t tag_flags;
    uint32_t ports[3];
    uint32_t bk_handle;
    uint32_t aux;
    uint32_t aux2;
    uint32_t meta;
} L0Slot;

typedef struct {
    uint32_t w[8];
} L0BkSlot;

typedef struct {
    uint32_t pos_id;
    uint32_t neg_id;
} ActivePair;

typedef struct {
    uint32_t op_flags;
    uint32_t wait_slot;
    uint32_t arg0_rope;
    uint32_t arg1_rope;
    uint32_t epoch_seq;
    uint32_t src_lane;
    uint32_t aux0;
    uint32_t aux1;
} IOMsg;

typedef struct {
    uint64_t seq;
    uint32_t w[8];
} RingCell;

typedef struct {
    uint32_t l0_cap;
    uint32_t l0_bk_cap;
    uint32_t active_mask;
    uint32_t io_ring_mask;
    uint64_t l0_free_head;
    uint64_t l0_bk_free_head;
    uint32_t l0_bump;
    uint32_t l0_bk_bump;
    uint32_t active_out_tail;
    uint32_t io_epoch;
    uint64_t req_enq_pos;
    uint32_t u_commits;
    uint32_t rule_lam_app_cnt;
    uint32_t rule_dup_lam_cnt;
    uint32_t rule_dup_app_cnt;
    uint32_t rule_dup_dup_cnt;
    uint32_t rule_era_cnt;
    uint32_t rule_lapp_cnt;
    uint32_t ctl_io_offloads;
    uint32_t slots_live;
    uint32_t slots_peak;
    uint32_t wavefronts_fired;
    uint32_t aba_cas_retries;
} L0Control;

typedef struct {
    uint64_t req_enq_pos;
    uint64_t req_deq_pos;
    uint64_t ack_enq_pos;
    uint64_t ack_deq_pos;
    uint32_t ring_cap;
    uint32_t ring_mask;
    uint32_t pushed_ok;
    uint32_t popped_ok;
    uint32_t ack_true_cnt;
    uint32_t ack_false_cnt;
    uint32_t spin_timeouts;
    uint32_t torn_reads;
} RingControl;

typedef struct {
    uint32_t kind_depth;
    uint32_t left_idx;
    uint32_t right_idx;
    int32_t  m_or_d;
    uint32_t k_or_exp_lo;
    uint32_t exp_hi_or_unf;
    int32_t  lo;
    int32_t  ts;
    int32_t  sh;
    uint32_t rc;
    uint32_t shortcut_idx;
    uint32_t base_pt_idx;
    uint32_t memo_head;
    uint32_t memo_bucket;
    uint64_t hash;
} L1RopeSlot;

typedef struct {
    int32_t  s_out;
    uint32_t bit_idx;
} BasePtSlot;

typedef struct {
    uint32_t kind_depth;
    uint32_t left_idx;
    uint32_t right_idx;
    int32_t  m_or_d;
    uint32_t k_or_exp_lo;
    uint32_t exp_hi_or_unf;
    int32_t  in_s_level;
    uint32_t in_bit_len;
    uint64_t in_bits;
    uint64_t out_bits;
    int32_t  out_s_level;
    uint32_t out_slot_or_len;
} L1WorkItem;

typedef struct {
    uint32_t rope_cap;
    uint32_t memo_mask;
    uint32_t rope_bump;
    uint32_t rope_live;
    uint32_t rope_peak;
    uint32_t memo_hits;
    uint32_t memo_inserts;
    uint32_t era_reclaimed;
    uint32_t oracle_evals;
    uint32_t transport_fast_hits;
    uint32_t repmod_folds;
    uint32_t era_overflows;
    uint64_t rope_free_heads[64];
} L1Control;

_Static_assert(sizeof(L0Slot)     == 32, "L0Slot must be 32B");
_Static_assert(sizeof(L0BkSlot)   == 32, "L0BkSlot must be 32B");
_Static_assert(sizeof(IOMsg)      == 32, "IOMsg must be 32B");
_Static_assert(sizeof(RingCell)   == 40, "RingCell must be 40B");
_Static_assert(sizeof(L1RopeSlot) == 64, "L1RopeSlot must be 64B");
_Static_assert(sizeof(BasePtSlot) ==  8, "BasePtSlot must be 8B");
_Static_assert(sizeof(L1WorkItem) == 56, "L1WorkItem must be 56B");
_Static_assert(offsetof(L0Slot, meta) == 28, "L0Slot.meta offset");
_Static_assert(offsetof(L1RopeSlot, rc) == 36, "L1RopeSlot.rc offset");
_Static_assert(offsetof(L1RopeSlot, hash) == 56, "L1RopeSlot.hash offset");
_Static_assert(offsetof(L1Control, rope_free_heads) == 48, "L1Control.rope_free_heads offset");

// =============================================================================
// Dynamic Vulkan Function Table (loaded from vulkan-1.dll)
// =============================================================================

#define VK_FN(name) static PFN_##name p##name = NULL
VK_FN(vkGetInstanceProcAddr);
VK_FN(vkCreateInstance);
VK_FN(vkDestroyInstance);
VK_FN(vkEnumeratePhysicalDevices);
VK_FN(vkGetPhysicalDeviceProperties);
VK_FN(vkGetPhysicalDeviceMemoryProperties);
VK_FN(vkGetPhysicalDeviceQueueFamilyProperties);
VK_FN(vkCreateDevice);
VK_FN(vkDestroyDevice);
VK_FN(vkGetDeviceQueue);
VK_FN(vkCreateBuffer);
VK_FN(vkDestroyBuffer);
VK_FN(vkGetBufferMemoryRequirements);
VK_FN(vkAllocateMemory);
VK_FN(vkFreeMemory);
VK_FN(vkBindBufferMemory);
VK_FN(vkMapMemory);
VK_FN(vkUnmapMemory);
VK_FN(vkCreateShaderModule);
VK_FN(vkDestroyShaderModule);
VK_FN(vkCreateDescriptorSetLayout);
VK_FN(vkDestroyDescriptorSetLayout);
VK_FN(vkCreatePipelineLayout);
VK_FN(vkDestroyPipelineLayout);
VK_FN(vkCreateComputePipelines);
VK_FN(vkDestroyPipeline);
VK_FN(vkCreateDescriptorPool);
VK_FN(vkDestroyDescriptorPool);
VK_FN(vkAllocateDescriptorSets);
VK_FN(vkUpdateDescriptorSets);
VK_FN(vkCreateCommandPool);
VK_FN(vkDestroyCommandPool);
VK_FN(vkAllocateCommandBuffers);
VK_FN(vkBeginCommandBuffer);
VK_FN(vkEndCommandBuffer);
VK_FN(vkResetCommandBuffer);
VK_FN(vkCmdBindPipeline);
VK_FN(vkCmdBindDescriptorSets);
VK_FN(vkCmdPushConstants);
VK_FN(vkCmdDispatch);
VK_FN(vkCmdPipelineBarrier);
VK_FN(vkQueueSubmit);
VK_FN(vkQueueWaitIdle);
VK_FN(vkCreateFence);
VK_FN(vkDestroyFence);
VK_FN(vkWaitForFences);
VK_FN(vkResetFences);

#define LOAD_INST_FN(inst, name) p##name = (PFN_##name)pvkGetInstanceProcAddr(inst, #name)

static double now_ms(void) {
    LARGE_INTEGER freq, cnt;
    QueryPerformanceFrequency(&freq);
    QueryPerformanceCounter(&cnt);
    return (double)cnt.QuadPart * 1000.0 / (double)freq.QuadPart;
}

static void vk_check(VkResult r, const char* msg) {
    if (r != VK_SUCCESS) {
        fprintf(stderr, "VULKAN ERROR (%d): %s\n", (int)r, msg);
        exit(1);
    }
}

typedef struct {
    VkBuffer buf;
    VkDeviceMemory mem;
    VkDeviceSize size;
    void* mapped;
} GpuBuf;

static uint32_t find_mem_type(VkPhysicalDevice phys, uint32_t filter, VkMemoryPropertyFlags preferred, VkMemoryPropertyFlags fallback) {
    VkPhysicalDeviceMemoryProperties mp;
    pvkGetPhysicalDeviceMemoryProperties(phys, &mp);
    for (uint32_t i = 0; i < mp.memoryTypeCount; ++i) {
        if ((filter & (1u << i)) && ((mp.memoryTypes[i].propertyFlags & preferred) == preferred)) {
            return i;
        }
    }
    for (uint32_t i = 0; i < mp.memoryTypeCount; ++i) {
        if ((filter & (1u << i)) && ((mp.memoryTypes[i].propertyFlags & fallback) == fallback)) {
            return i;
        }
    }
    fprintf(stderr, "Failed to find suitable Vulkan memory type\n");
    exit(1);
}

static GpuBuf create_buf(VkPhysicalDevice phys, VkDevice dev, VkDeviceSize size) {
    GpuBuf b = {0};
    b.size = size;
    VkBufferCreateInfo bi = { VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO };
    bi.size = size;
    bi.usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT;
    bi.sharingMode = VK_SHARING_MODE_EXCLUSIVE;
    vk_check(pvkCreateBuffer(dev, &bi, NULL, &b.buf), "vkCreateBuffer");

    VkMemoryRequirements mr;
    pvkGetBufferMemoryRequirements(dev, b.buf, &mr);

    VkMemoryAllocateInfo ai = { VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO };
    ai.allocationSize = mr.size;
    ai.memoryTypeIndex = find_mem_type(
        phys, mr.memoryTypeBits,
        VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT | VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT,
        VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT);
    vk_check(pvkAllocateMemory(dev, &ai, NULL, &b.mem), "vkAllocateMemory");
    vk_check(pvkBindBufferMemory(dev, b.buf, b.mem, 0), "vkBindBufferMemory");
    vk_check(pvkMapMemory(dev, b.mem, 0, size, 0, &b.mapped), "vkMapMemory");
    memset(b.mapped, 0, (size_t)size);
    return b;
}

static void destroy_buf(VkDevice dev, GpuBuf* b) {
    pvkUnmapMemory(dev, b->mem);
    pvkDestroyBuffer(dev, b->buf, NULL);
    pvkFreeMemory(dev, b->mem, NULL);
}

static VkShaderModule load_spv(VkDevice dev, const char* path) {
    FILE* f = fopen(path, "rb");
    if (!f) {
        fprintf(stderr, "Cannot open SPIR-V file: %s\n", path);
        exit(1);
    }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint32_t* code = (uint32_t*)malloc((size_t)sz);
    if (!code || fread(code, 1, (size_t)sz, f) != (size_t)sz) {
        fprintf(stderr, "Failed reading SPIR-V file: %s\n", path);
        exit(1);
    }
    fclose(f);
    VkShaderModuleCreateInfo ci = { VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO };
    ci.codeSize = (size_t)sz;
    ci.pCode = code;
    VkShaderModule mod = VK_NULL_HANDLE;
    vk_check(pvkCreateShaderModule(dev, &ci, NULL, &mod), path);
    free(code);
    return mod;
}

typedef struct {
    VkDescriptorSetLayout dsl;
    VkPipelineLayout pl;
    VkPipeline pipe;
    VkDescriptorPool dpool;
    VkDescriptorSet dset;
} ComputePipe;

static ComputePipe make_pipe(VkDevice dev, const char* spv_path, uint32_t num_bindings, GpuBuf* bufs, uint32_t pc_size) {
    ComputePipe cp = {0};
    VkDescriptorSetLayoutBinding bindings[8];
    for (uint32_t i = 0; i < num_bindings; ++i) {
        bindings[i].binding = i;
        bindings[i].descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
        bindings[i].descriptorCount = 1;
        bindings[i].stageFlags = VK_SHADER_STAGE_COMPUTE_BIT;
        bindings[i].pImmutableSamplers = NULL;
    }
    VkDescriptorSetLayoutCreateInfo dsl_ci = { VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO };
    dsl_ci.bindingCount = num_bindings;
    dsl_ci.pBindings = bindings;
    vk_check(pvkCreateDescriptorSetLayout(dev, &dsl_ci, NULL, &cp.dsl), "CreateDSL");

    VkPushConstantRange pcr = { VK_SHADER_STAGE_COMPUTE_BIT, 0, pc_size };
    VkPipelineLayoutCreateInfo pl_ci = { VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO };
    pl_ci.setLayoutCount = 1;
    pl_ci.pSetLayouts = &cp.dsl;
    pl_ci.pushConstantRangeCount = 1;
    pl_ci.pPushConstantRanges = &pcr;
    vk_check(pvkCreatePipelineLayout(dev, &pl_ci, NULL, &cp.pl), "CreatePL");

    VkShaderModule mod = load_spv(dev, spv_path);
    VkComputePipelineCreateInfo p_ci = { VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO };
    p_ci.stage.sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO;
    p_ci.stage.stage = VK_SHADER_STAGE_COMPUTE_BIT;
    p_ci.stage.module = mod;
    p_ci.stage.pName = "main";
    p_ci.layout = cp.pl;
    vk_check(pvkCreateComputePipelines(dev, VK_NULL_HANDLE, 1, &p_ci, NULL, &cp.pipe), "CreateComputePipe");
    pvkDestroyShaderModule(dev, mod, NULL);

    VkDescriptorPoolSize ps = { VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, num_bindings };
    VkDescriptorPoolCreateInfo dp_ci = { VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO };
    dp_ci.maxSets = 1;
    dp_ci.poolSizeCount = 1;
    dp_ci.pPoolSizes = &ps;
    vk_check(pvkCreateDescriptorPool(dev, &dp_ci, NULL, &cp.dpool), "CreateDPool");

    VkDescriptorSetAllocateInfo ds_ai = { VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO };
    ds_ai.descriptorPool = cp.dpool;
    ds_ai.descriptorSetCount = 1;
    ds_ai.pSetLayouts = &cp.dsl;
    vk_check(pvkAllocateDescriptorSets(dev, &ds_ai, &cp.dset), "AllocDS");

    VkDescriptorBufferInfo dbis[8];
    VkWriteDescriptorSet writes[8];
    for (uint32_t i = 0; i < num_bindings; ++i) {
        dbis[i].buffer = bufs[i].buf;
        dbis[i].offset = 0;
        dbis[i].range = bufs[i].size;
        memset(&writes[i], 0, sizeof(VkWriteDescriptorSet));
        writes[i].sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET;
        writes[i].dstSet = cp.dset;
        writes[i].dstBinding = i;
        writes[i].descriptorCount = 1;
        writes[i].descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
        writes[i].pBufferInfo = &dbis[i];
    }
    pvkUpdateDescriptorSets(dev, num_bindings, writes, 0, NULL);
    return cp;
}

static void destroy_pipe(VkDevice dev, ComputePipe* cp) {
    pvkDestroyDescriptorPool(dev, cp->dpool, NULL);
    pvkDestroyPipeline(dev, cp->pipe, NULL);
    pvkDestroyPipelineLayout(dev, cp->pl, NULL);
    pvkDestroyDescriptorSetLayout(dev, cp->dsl, NULL);
}

static double dispatch_sync(VkDevice dev, VkQueue q, VkCommandBuffer cmd, VkFence fence,
                            ComputePipe* cp, const void* pc, uint32_t pc_size, uint32_t gx) {
    vk_check(pvkResetCommandBuffer(cmd, 0), "ResetCmd");
    VkCommandBufferBeginInfo bi = { VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO };
    bi.flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT;
    vk_check(pvkBeginCommandBuffer(cmd, &bi), "BeginCmd");
    pvkCmdBindPipeline(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, cp->pipe);
    pvkCmdBindDescriptorSets(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, cp->pl, 0, 1, &cp->dset, 0, NULL);
    pvkCmdPushConstants(cmd, cp->pl, VK_SHADER_STAGE_COMPUTE_BIT, 0, pc_size, pc);
    pvkCmdDispatch(cmd, gx, 1, 1);
    vk_check(pvkEndCommandBuffer(cmd), "EndCmd");

    vk_check(pvkResetFences(dev, 1, &fence), "ResetFence");
    VkSubmitInfo si = { VK_STRUCTURE_TYPE_SUBMIT_INFO };
    si.commandBufferCount = 1;
    si.pCommandBuffers = &cmd;
    double t0 = now_ms();
    vk_check(pvkQueueSubmit(q, 1, &si, fence), "QueueSubmit");
    vk_check(pvkWaitForFences(dev, 1, &fence, VK_TRUE, UINT64_MAX), "WaitFence");
    double t1 = now_ms();
    return t1 - t0;
}

static uint32_t ep_port(uint32_t nid, uint32_t slot) { return ((nid + 1u) << 3) | (slot & 7u); }

int main(int argc, char** argv) {
    const char* spv_dir = (argc > 1) ? argv[1] : ".";
    HMODULE dll = LoadLibraryA("vulkan-1.dll");
    if (!dll) {
        fprintf(stderr, "Failed to load vulkan-1.dll\n");
        return 1;
    }
    pvkGetInstanceProcAddr = (PFN_vkGetInstanceProcAddr)GetProcAddress(dll, "vkGetInstanceProcAddr");
    pvkCreateInstance = (PFN_vkCreateInstance)pvkGetInstanceProcAddr(NULL, "vkCreateInstance");

    VkApplicationInfo app = { VK_STRUCTURE_TYPE_APPLICATION_INFO };
    app.pApplicationName = "IN4IN-HW-Vulkan-Smoke";
    app.apiVersion = VK_API_VERSION_1_3;

    VkInstanceCreateInfo ici = { VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO };
    ici.pApplicationInfo = &app;
    VkInstance inst = VK_NULL_HANDLE;
    vk_check(pvkCreateInstance(&ici, NULL, &inst), "vkCreateInstance");

    LOAD_INST_FN(inst, vkDestroyInstance);
    LOAD_INST_FN(inst, vkEnumeratePhysicalDevices);
    LOAD_INST_FN(inst, vkGetPhysicalDeviceProperties);
    LOAD_INST_FN(inst, vkGetPhysicalDeviceMemoryProperties);
    LOAD_INST_FN(inst, vkGetPhysicalDeviceQueueFamilyProperties);
    LOAD_INST_FN(inst, vkCreateDevice);
    LOAD_INST_FN(inst, vkDestroyDevice);
    LOAD_INST_FN(inst, vkGetDeviceQueue);
    LOAD_INST_FN(inst, vkCreateBuffer);
    LOAD_INST_FN(inst, vkDestroyBuffer);
    LOAD_INST_FN(inst, vkGetBufferMemoryRequirements);
    LOAD_INST_FN(inst, vkAllocateMemory);
    LOAD_INST_FN(inst, vkFreeMemory);
    LOAD_INST_FN(inst, vkBindBufferMemory);
    LOAD_INST_FN(inst, vkMapMemory);
    LOAD_INST_FN(inst, vkUnmapMemory);
    LOAD_INST_FN(inst, vkCreateShaderModule);
    LOAD_INST_FN(inst, vkDestroyShaderModule);
    LOAD_INST_FN(inst, vkCreateDescriptorSetLayout);
    LOAD_INST_FN(inst, vkDestroyDescriptorSetLayout);
    LOAD_INST_FN(inst, vkCreatePipelineLayout);
    LOAD_INST_FN(inst, vkDestroyPipelineLayout);
    LOAD_INST_FN(inst, vkCreateComputePipelines);
    LOAD_INST_FN(inst, vkDestroyPipeline);
    LOAD_INST_FN(inst, vkCreateDescriptorPool);
    LOAD_INST_FN(inst, vkDestroyDescriptorPool);
    LOAD_INST_FN(inst, vkAllocateDescriptorSets);
    LOAD_INST_FN(inst, vkUpdateDescriptorSets);
    LOAD_INST_FN(inst, vkCreateCommandPool);
    LOAD_INST_FN(inst, vkDestroyCommandPool);
    LOAD_INST_FN(inst, vkAllocateCommandBuffers);
    LOAD_INST_FN(inst, vkBeginCommandBuffer);
    LOAD_INST_FN(inst, vkEndCommandBuffer);
    LOAD_INST_FN(inst, vkResetCommandBuffer);
    LOAD_INST_FN(inst, vkCmdBindPipeline);
    LOAD_INST_FN(inst, vkCmdBindDescriptorSets);
    LOAD_INST_FN(inst, vkCmdPushConstants);
    LOAD_INST_FN(inst, vkCmdDispatch);
    LOAD_INST_FN(inst, vkCmdPipelineBarrier);
    LOAD_INST_FN(inst, vkQueueSubmit);
    LOAD_INST_FN(inst, vkQueueWaitIdle);
    LOAD_INST_FN(inst, vkCreateFence);
    LOAD_INST_FN(inst, vkDestroyFence);
    LOAD_INST_FN(inst, vkWaitForFences);
    LOAD_INST_FN(inst, vkResetFences);

    uint32_t dev_cnt = 0;
    pvkEnumeratePhysicalDevices(inst, &dev_cnt, NULL);
    VkPhysicalDevice phys_list[8];
    if (dev_cnt > 8) dev_cnt = 8;
    pvkEnumeratePhysicalDevices(inst, &dev_cnt, phys_list);

    VkPhysicalDevice phys = phys_list[0];
    VkPhysicalDeviceProperties props;
    for (uint32_t i = 0; i < dev_cnt; ++i) {
        pvkGetPhysicalDeviceProperties(phys_list[i], &props);
        if (props.deviceType == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU) {
            phys = phys_list[i];
            break;
        }
    }
    pvkGetPhysicalDeviceProperties(phys, &props);
    printf("VULKAN_DEVICE: %s (API %u.%u.%u)\n",
           props.deviceName,
           VK_VERSION_MAJOR(props.apiVersion),
           VK_VERSION_MINOR(props.apiVersion),
           VK_VERSION_PATCH(props.apiVersion));

    uint32_t qf_cnt = 0;
    pvkGetPhysicalDeviceQueueFamilyProperties(phys, &qf_cnt, NULL);
    VkQueueFamilyProperties qfs[16];
    if (qf_cnt > 16) qf_cnt = 16;
    pvkGetPhysicalDeviceQueueFamilyProperties(phys, &qf_cnt, qfs);
    uint32_t compute_qf = 0;
    for (uint32_t i = 0; i < qf_cnt; ++i) {
        if (qfs[i].queueFlags & VK_QUEUE_COMPUTE_BIT) { compute_qf = i; break; }
    }

    float qprio = 1.0f;
    VkDeviceQueueCreateInfo qci = { VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO };
    qci.queueFamilyIndex = compute_qf;
    qci.queueCount = 1;
    qci.pQueuePriorities = &qprio;

    VkPhysicalDeviceVulkan12Features v12 = { VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_2_FEATURES };
    v12.shaderBufferInt64Atomics = VK_TRUE;
    v12.vulkanMemoryModel = VK_TRUE;
    v12.vulkanMemoryModelDeviceScope = VK_TRUE;
    v12.shaderSubgroupExtendedTypes = VK_TRUE;

    VkPhysicalDeviceFeatures feats = {0};
    feats.shaderInt64 = VK_TRUE;

    VkDeviceCreateInfo dci = { VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO };
    dci.pNext = &v12;
    dci.queueCreateInfoCount = 1;
    dci.pQueueCreateInfos = &qci;
    dci.pEnabledFeatures = &feats;

    VkDevice dev = VK_NULL_HANDLE;
    vk_check(pvkCreateDevice(phys, &dci, NULL, &dev), "vkCreateDevice");
    VkQueue queue = VK_NULL_HANDLE;
    pvkGetDeviceQueue(dev, compute_qf, 0, &queue);

    VkCommandPoolCreateInfo cp_ci = { VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO };
    cp_ci.queueFamilyIndex = compute_qf;
    cp_ci.flags = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT;
    VkCommandPool cmd_pool = VK_NULL_HANDLE;
    vk_check(pvkCreateCommandPool(dev, &cp_ci, NULL, &cmd_pool), "CreateCmdPool");

    VkCommandBufferAllocateInfo cb_ai = { VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO };
    cb_ai.commandPool = cmd_pool;
    cb_ai.level = VK_COMMAND_BUFFER_LEVEL_PRIMARY;
    cb_ai.commandBufferCount = 1;
    VkCommandBuffer cmd = VK_NULL_HANDLE;
    vk_check(pvkAllocateCommandBuffers(dev, &cb_ai, &cmd), "AllocCmdBuf");

    VkFenceCreateInfo fci = { VK_STRUCTURE_TYPE_FENCE_CREATE_INFO };
    VkFence fence = VK_NULL_HANDLE;
    vk_check(pvkCreateFence(dev, &fci, NULL, &fence), "CreateFence");

    char path_buf[512];

    // =========================================================================
    // TEST 1 & 2: `l0_rule_bucket_reduce.opt.spv` (Wavefront + Omega 16384x1000)
    // =========================================================================
    {
        const uint32_t N_NETS = 16384;
        const uint32_t L0_CAP = N_NETS * 16 + 1024;
        GpuBuf bufs[6];
        bufs[0] = create_buf(phys, dev, (VkDeviceSize)L0_CAP * sizeof(L0Slot));
        bufs[1] = create_buf(phys, dev, 1024 * sizeof(L0BkSlot));
        bufs[2] = create_buf(phys, dev, 4096 * sizeof(ActivePair));
        bufs[3] = create_buf(phys, dev, 4096 * sizeof(ActivePair));
        bufs[4] = create_buf(phys, dev, 1024 * sizeof(RingCell));
        bufs[5] = create_buf(phys, dev, sizeof(L0Control));

        snprintf(path_buf, sizeof(path_buf), "%s\\l0_rule_bucket_reduce.opt.spv", spv_dir);
        ComputePipe pipe = make_pipe(dev, path_buf, 6, bufs, 16);

        // Test 1A: Rule-bucketed wavefront reduce (32 LAM><APP + 16 DUP><LAM + 16 ERA><LAM = 64 pairs)
        L0Slot* slots = (L0Slot*)bufs[0].mapped;
        ActivePair* ain = (ActivePair*)bufs[2].mapped;
        RingCell* rring = (RingCell*)bufs[4].mapped;
        for (uint32_t i = 0; i < 1024; ++i) rring[i].seq = i;

        for (uint32_t i = 0; i < 64; ++i) {
            uint32_t p = i * 2;
            uint32_t n = i * 2 + 1;
            ain[i].pos_id = p;
            ain[i].neg_id = n;
            slots[p].ports[0] = ep_port(n, 0);
            slots[n].ports[0] = ep_port(p, 0);
            slots[p].ports[1] = 1; slots[p].ports[2] = 1;
            slots[n].ports[1] = 1; slots[n].ports[2] = 1;
            if (i < 32) {
                slots[p].tag_flags = 1u | (1u << 4) | (1u << 5); // LAM
                slots[n].tag_flags = 2u | (1u << 5);             // APP
            } else if (i < 48) {
                slots[p].tag_flags = 1u | (1u << 4) | (1u << 5); // LAM
                slots[n].tag_flags = 10u | (1u << 5);            // DUP_NEG
            } else {
                slots[p].tag_flags = 7u | (1u << 4) | (1u << 5); // ERA_POS
                slots[n].tag_flags = 2u | (1u << 5);             // APP
            }
        }
        L0Control* lc = (L0Control*)bufs[5].mapped;
        lc->l0_cap = L0_CAP;
        lc->l0_bk_cap = 1024;
        lc->active_mask = 4095;
        lc->io_ring_mask = 1023;
        lc->l0_free_head = (1ULL << 32) | 0xFFFFFFFFULL;
        lc->l0_bk_free_head = (1ULL << 32) | 0xFFFFFFFFULL;
        lc->l0_bump = 128;
        lc->slots_live = 128;
        lc->slots_peak = 128;

        uint32_t pc_wf[4] = { 0u, 64u, 1u, 0u };
        double t_wf = dispatch_sync(dev, queue, cmd, fence, &pipe, pc_wf, 16, 2);
        printf("TEST1_L0_WAVEFRONT: time_ms=%.4f u_commits=%u lam_app=%u dup_lam=%u era=%u deferred=%u live=%u aba_tag=%u\n",
               t_wf, lc->u_commits, lc->rule_lam_app_cnt, lc->rule_dup_lam_cnt,
               lc->rule_era_cnt, lc->active_out_tail, lc->slots_live,
               (uint32_t)(lc->l0_free_head >> 32));

        // Test 1B: Batched Omega(16,384 x 1,000) = 16,384,000 real 32B L0Slot commits on RTX 4080!
        memset(lc, 0, sizeof(L0Control));
        lc->l0_cap = L0_CAP;
        lc->l0_free_head = (1ULL << 32) | 0xFFFFFFFFULL;
        uint32_t pc_om[4] = { 1u, N_NETS, 1000u, 0u };
        // Warmup + timed run
        double t_om = dispatch_sync(dev, queue, cmd, fence, &pipe, pc_om, 16, N_NETS / 32);
        double gips = ((double)lc->u_commits) / (t_om * 1e6);
        printf("TEST2_L0_OMEGA_16384x1000: time_ms=%.4f commits=%u gips=%.4f exact=%s\n",
               t_om, lc->u_commits, gips, (lc->u_commits == 16384000u) ? "PASS" : "FAIL");

        destroy_pipe(dev, &pipe);
        for (int i = 0; i < 6; ++i) destroy_buf(dev, &bufs[i]);
    }

    // =========================================================================
    // TEST 3: `ctl_io_warp_agg_ring.opt.spv` (32,768 IOMsg Round-Trip)
    // =========================================================================
    {
        const uint32_t N_MSG = 32768;
        const uint32_t RING_CAP = 65536;
        GpuBuf bufs[5];
        bufs[0] = create_buf(phys, dev, (VkDeviceSize)RING_CAP * sizeof(RingCell));
        bufs[1] = create_buf(phys, dev, (VkDeviceSize)RING_CAP * sizeof(RingCell));
        bufs[2] = create_buf(phys, dev, (VkDeviceSize)N_MSG * sizeof(IOMsg));
        bufs[3] = create_buf(phys, dev, (VkDeviceSize)N_MSG * sizeof(IOMsg));
        bufs[4] = create_buf(phys, dev, sizeof(RingControl));

        RingCell* rr = (RingCell*)bufs[0].mapped;
        RingCell* ar = (RingCell*)bufs[1].mapped;
        for (uint32_t i = 0; i < RING_CAP; ++i) { rr[i].seq = i; ar[i].seq = i; }

        IOMsg* inm = (IOMsg*)bufs[2].mapped;
        for (uint32_t i = 0; i < N_MSG; ++i) {
            inm[i].op_flags  = 1u;
            inm[i].wait_slot = i;
            inm[i].arg0_rope = (i & 1u) ? (i + 7u) : (i + 7u);
            inm[i].arg1_rope = (i & 1u) ? (i + 7u) : (i + 9u);
            inm[i].epoch_seq = i;
            inm[i].src_lane  = i & 31u;
            inm[i].aux0      = 0x12340000u | (i & 0xFFFFu);
            inm[i].aux1      = i ^ 0xA5A55A5Au;
        }
        RingControl* rc = (RingControl*)bufs[4].mapped;
        rc->ring_cap = RING_CAP;
        rc->ring_mask = RING_CAP - 1;

        snprintf(path_buf, sizeof(path_buf), "%s\\ctl_io_warp_agg_ring.opt.spv", spv_dir);
        ComputePipe pipe = make_pipe(dev, path_buf, 5, bufs, 16);

        uint32_t pc0[4] = { 0u, N_MSG, 65536u, 0u };
        uint32_t pc1[4] = { 1u, N_MSG, 65536u, 0u };
        uint32_t pc2[4] = { 2u, N_MSG, 65536u, 0u };
        double t0 = dispatch_sync(dev, queue, cmd, fence, &pipe, pc0, 16, N_MSG / 32);
        double t1 = dispatch_sync(dev, queue, cmd, fence, &pipe, pc1, 16, N_MSG / 32);
        double t2 = dispatch_sync(dev, queue, cmd, fence, &pipe, pc2, 16, N_MSG / 32);
        double tot = t0 + t1 + t2;
        double mmsgs = (double)N_MSG / (tot * 1000.0);
        int pass = (rc->pushed_ok == N_MSG && rc->popped_ok == N_MSG &&
                    rc->ack_true_cnt == N_MSG / 2 && rc->ack_false_cnt == N_MSG / 2 &&
                    rc->spin_timeouts == 0 && rc->torn_reads == 0);
        printf("TEST3_CTL_IO_RING_32768: total_ms=%.4f (push=%.4f pop=%.4f drain=%.4f) mmsgs_s=%.2f pushed=%u popped=%u ack_t=%u ack_f=%u timeouts=%u torn=%u status=%s\n",
               tot, t0, t1, t2, mmsgs, rc->pushed_ok, rc->popped_ok,
               rc->ack_true_cnt, rc->ack_false_cnt, rc->spin_timeouts, rc->torn_reads,
               pass ? "PASS" : "FAIL");

        destroy_pipe(dev, &pipe);
        for (int i = 0; i < 5; ++i) destroy_buf(dev, &bufs[i]);
    }

    // =========================================================================
    // TEST 4: `l1_pure_fplus_oracle.opt.spv` (65,536 CTL_MEMO + Pure-F+ + CTL_ERA)
    // =========================================================================
    {
        const uint32_t N_TH = 65536;
        const uint32_t N_KEYS = 16384;
        const uint32_t ROPE_CAP = 131072;
        const uint32_t MEMO_CAP = 131072;
        GpuBuf bufs[5];
        bufs[0] = create_buf(phys, dev, (VkDeviceSize)ROPE_CAP * sizeof(L1RopeSlot));
        bufs[1] = create_buf(phys, dev, (VkDeviceSize)MEMO_CAP * sizeof(uint64_t));
        bufs[2] = create_buf(phys, dev, (VkDeviceSize)N_TH * sizeof(L1WorkItem));
        bufs[3] = create_buf(phys, dev, 1024 * sizeof(BasePtSlot));
        bufs[4] = create_buf(phys, dev, sizeof(L1Control));

        L1WorkItem* it = (L1WorkItem*)bufs[2].mapped;
        for (uint32_t i = 0; i < N_TH; ++i) {
            uint32_t k = i % N_KEYS;
            // BShift(m = k & 7, k_shift = (k >> 3) + 1, forward)
            it[i].kind_depth    = 1u | (1u << 8);
            it[i].left_idx      = 0u;
            it[i].right_idx     = 0u;
            it[i].m_or_d        = (int32_t)(k & 7u);
            it[i].k_or_exp_lo   = ((k >> 3) + 1u);
            it[i].exp_hi_or_unf = 1u;
            it[i].in_s_level    = 10;
            it[i].in_bit_len    = 16;
            it[i].in_bits       = 0xA5A5000000000000ULL;
        }
        L1Control* lc = (L1Control*)bufs[4].mapped;
        lc->rope_cap = ROPE_CAP;
        lc->memo_mask = MEMO_CAP - 1;
        lc->rope_bump = 3; // 0=ID, 1=X0, 2=DEL0_FWD
        for (uint32_t sh = 0; sh < 64; ++sh) {
            lc->rope_free_heads[sh] = (1ULL << 32) | 0xFFFFFFFFULL;
        }

        snprintf(path_buf, sizeof(path_buf), "%s\\l1_pure_fplus_oracle.opt.spv", spv_dir);
        ComputePipe pipe = make_pipe(dev, path_buf, 5, bufs, 16);

        // Stage A: 65,536 threads intern 16,384 unique keys (4x sharing)
        uint32_t pc0[4] = { 0u, N_TH, 64u, 0u };
        double t_memo = dispatch_sync(dev, queue, cmd, fence, &pipe, pc0, 16, N_TH / 32);
        uint32_t mid_live = lc->rope_live;
        uint32_t ins = lc->memo_inserts;
        uint32_t hits = lc->memo_hits;

        // Stage B: Stackless Pure-F+ + Transport + RepMod oracle on first 16,384 items
        for (uint32_t i = 0; i < N_KEYS; ++i) {
            it[i].left_idx = it[i].out_slot_or_len;
        }
        uint32_t pc1[4] = { 1u, N_KEYS, 64u, 0u };
        double t_ora = dispatch_sync(dev, queue, cmd, fence, &pipe, pc1, 16, N_KEYS / 32);
        uint32_t ora_ok = 0;
        for (uint32_t i = 0; i < N_KEYS; ++i) {
            uint32_t eff_k = ((i >> 3) + 1u);
            if (eff_k > 64u) eff_k = (eff_k % 64u) + 64u;
            int32_t expected_s = 10 + (int32_t)eff_k;
            if (it[i].out_s_level == expected_s) ora_ok++;
        }

        // Restore out_slot_or_len for first 16,384 items (Stage B overwrote out_slot_or_len with blen!)
        for (uint32_t i = 0; i < N_KEYS; ++i) {
            it[i].out_slot_or_len = it[i].left_idx;
        }
        // Stage C: 65,536 threads concurrently drop via CTL_ERA -> 0 leaks!
        uint32_t pc2[4] = { 2u, N_TH, 64u, 0u };
        double t_era = dispatch_sync(dev, queue, cmd, fence, &pipe, pc2, 16, N_TH / 32);

        int pass = (ins == N_KEYS && hits == (N_TH - N_KEYS) && mid_live == N_KEYS &&
                    ora_ok == N_KEYS && lc->rope_live == 0 && lc->era_reclaimed == N_KEYS &&
                    lc->era_overflows == 0);
        printf("TEST4_L1_ORACLE_MEMO_ERA: memo_ms=%.4f ora_ms=%.4f era_ms=%.4f inserts=%u hits=%u mid_live=%u ora_exact=%u/%u trans_fast=%u repmod_folds=%u final_live=%u reclaimed=%u status=%s\n",
               t_memo, t_ora, t_era, ins, hits, mid_live, ora_ok, N_KEYS,
               lc->transport_fast_hits, lc->repmod_folds, lc->rope_live, lc->era_reclaimed,
               pass ? "PASS" : "FAIL");

        destroy_pipe(dev, &pipe);
        for (int i = 0; i < 5; ++i) destroy_buf(dev, &bufs[i]);
    }

    pvkDestroyFence(dev, fence, NULL);
    pvkDestroyCommandPool(dev, cmd_pool, NULL);
    pvkDestroyDevice(dev, NULL);
    pvkDestroyInstance(inst, NULL);
    FreeLibrary(dll);
    return 0;
}
