"""The complete AltS1 beta oracle. No point evaluator or global history."""
# (size, zero-based APP positions whose bit is True). See template.py.
MASKS=(
    (47,(7,15,17,18,19,21,24,28,36,38,43,44,45)),
    (233,(2,5,14,16,19,24,26,29,32,41,43,46,51,53,56,59,68,70,73,78,80,
          83,86,95,97,100,105,107,108,110,111,112,113,116,119,128,130,133,
          138,140,143,146,155,157,160,165,167,170,173,182,184,187,192,194,
          197,200,209,211,214,219,221,226,227,228,229,230,231)))
# 1 on the y-z application and the final application of F.
# s on both fans binding the first variable in F, z on its innermost lambda.
F_ROLES='00s01z1s000'
S_ROLES='00000'+F_ROLES+'1'

def initial(plan):
    """One character per initial node, in compiler postorder."""
    for block in reversed(plan):
        count,positive=MASKS[block]
        for i in range(count):yield '1' if i in positive else '0'
    yield from '?00' # BASE2
    for k in range(len(plan)):
        yield from '101' if k else '11' # s T, optional shared s, B (...)
    yield from '000001'  # C2 and application to it
    yield from '00rd01'  # second C2 (red fan) and application
    yield '0' # lambda s
    yield from S_ROLES
    yield from '10' # root application and nfrc

def branch(x,y):
    return x in ('d','Z') if y=='?' else y=='1'

def ann(x,y):
    return (x in 'shr')==(y in 'shr')

def children(rule,x,y):
    """Roles of new nodes, in order of allocation. Erasers have role 0."""
    if rule in ('dup_lam','LN'):
        u=('Z' if y=='h' else 'z') if x in ('z','Z') else x
        v='h' if y=='s' else ('r' if y in 'hr' else '0')
        return u+u+v+v
    if rule in ('dup_app','PA'):return y+y+('rr' if x in 'shr' else '00')
    if rule in ('dup_comm','comm'):return y+y+x+x
    if rule=='lam_nfrcNeg':return x+'00'
    if rule.startswith('nfrcPos_'):return y
    if rule=='dupPos_nfrcNeg':return '00'+x
    return ''

def totals(m,d=None):
    if d is None:d=m//2
    c=m-d
    return 2*m*m+12*m+16+19*c+98*d,6*m+6+12*c+66*d
