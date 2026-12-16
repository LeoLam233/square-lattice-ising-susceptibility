#!/usr/bin/env python3
"""Independently check the exported Lean dependency graphs, including both
type and value edges, and cross-check each #print axioms result. No packages."""
from collections import deque,Counter
import csv, hashlib, json, re, sys
from pathlib import Path
if not __debug__:
    raise SystemExit('Run Python without -O to enable all checks.')
allowed=('propext','Classical.choice','Quot.sound')
spin='LinIsing.UISDC.RealSpin.'
f='LinIsing.ISO.Sharp.'
roots={'ISO':f+'revised_isotropic','UISDC':spin+'Equality.revised_anisotropic'}
same_limits=['Curve.first_limit','Particles.plane_series','Particles.positive_series']
common=same_limits+['scalar_expansion','Curve.all_widths','Particles.width_limit','Particles.vacuum','Four.finite_graph_ghs']
required={'ISO':['LinIsing.UISDC.IsotropicResponse.manuscript_from_sources']+[spin+n for n in (common+['iso_ff','iso_boundary','Four.simple_graph_ghs','isotropic_sites_and_response','manuscript_isotropic','Edges.all_pairs'])]+[f+n for n in ['proposition6','proposition6_uniform','Five.appendixB_both','Five.B_rounding','Five.physical_radial']],
          'UISDC':['LinIsing.UISDC.RealPlane.manuscript_from_sources']+[spin+n for n in (common+['Edges.finite_comparison','Equality.boxes_all','Equality.mixture_all','Equality.critical_zero','Equality.all_locals','Equality.all_sources','Equality.via_equilibrium','Plus.state_and_cluster','Equality.pressure_limit'])]}
def parse_readback(log):
    names={}
    body=log.read_text()
    assert 'error:' not in body and 'warning:' not in body
    for mt in re.finditer(r'^PAPER_ITEM_BEGIN\|(.+?)\n(.*?)^PAPER_ITEM_END\|(.+?)\n',body,re.M|re.S):
        n,statement,end=mt.groups()
        assert n==end and n not in names
        out=re.search(r"^'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",statement,re.M)
        assert out and out[1]==n,(n,statement[-280:])
        axioms=set()
        if out[2]:
            axioms=set(re.sub(r'\.\{[^}]*\}','',out[2]).replace('\n',' ').replace(' ','').split(','))
        assert axioms<=set(allowed),(n,axioms)
        decl=statement[:out.start()].strip()
        assert n in decl and len(decl)>len(n), (n,decl[:100])
        names[n]=(axioms,hashlib.sha256(decl.encode()).hexdigest())
    return names,body
def run(paper,graph,log,dest,baseline=False):
    dest.mkdir(exist_ok=True,parents=True)
    digest=hashlib.sha256(graph.read_bytes()).hexdigest()
    readback,body=parse_readback(log)
    with graph.open() as f:
        h=json.loads(next(f));g=[json.loads(s) for s in f]
    N=len(g)
    assert h['schema']==1 and h['nodes']==N>0
    assert len(h['roots'])==len(readback) and set(h['roots'])==set(readback)
    assert f"PAPER_GRAPH_COMPLETE|{N}|{len(readback)}|{paper}.graph.jsonl" in body
    assert set(h['axioms'])<=set(allowed)
    lookup={}
    prev=[[] for _ in g]
    axioms=set();edgecnt=[0,0,0]
    for j,(i,n,kind,m,t,v,extra,lines) in enumerate(g):
        assert i==j and n not in lookup, (j,n)
        lookup[n]=i
        if kind=='axiom': axioms.add(n)
        for u,links in enumerate((t,v,extra)):
            assert links==sorted(set(links))
            edgecnt[u]+=len(links)
            for k in links:
                assert 0<=k<N
                prev[k].append(i)
    assert axioms==set(h['axioms'])
    # Propagate three independent monotone bits backwards through all parents.
    # This includes mutually defined inductives, not just DAGs.
    flags=[0]*N
    for b,name in enumerate(allowed):
        if name not in axioms: continue
        q=[lookup[name]]
        while q:
            i=q.pop()
            if flags[i]&(1<<b): continue
            flags[i]|=1<<b
            q.extend(prev[i])
    counts=Counter()
    with (dest/(paper+'.root-audit.tsv')).open('w') as fh:
        out=csv.writer(fh,delimiter='\t',lineterminator='\n')
        out.writerow(['name','kind','module','first','last','transitive_axioms','printed_type_sha256','id'])
        for n in sorted(readback):
            idx=lookup[n]
            _,_,k,m,t,v,extra,lines=g[idx]
            got=[a for b,a in enumerate(allowed) if flags[idx]&(1<<b)]
            assert set(got)==readback[n][0], (n,got,readback[n])
            counts[k]+=1
            out.writerow([n,k,m,*(lines or ('','')),' '.join(got) or 'NONE',readback[n][1],idx])
    print(paper, 'graph',digest,'nodes',N,'edges[type,value,family]',edgecnt,'roots',len(readback),dict(counts))
    print('No unexpected axioms:',h['axioms'],'all roots agree with #print axioms')
    if baseline:return
    root=roots[paper]
    ix=lookup[root]
    assert g[ix][2]=='theorem'
    via={ix:None}
    queue=deque([ix])
    while queue:
        i=queue.popleft()
        for j,edge in ((5,'value'),(4,'type'),(6,'inductive')):
            for k in g[i][j]:
                if k in via:continue
                via[k]=(i,edge)
                queue.append(k)
    # The two expansion theorems are parallel packagings (one uses HasSum,
    # one the natural partial sums of exactly that series). Enforce direct
    # proof-body references to all three ingredients on both branches.
    for wrap in ['scalar_expansion','real_plane_expansion']:
        idx=lookup[spin+wrap]
        assert g[idx][2]=='theorem'
        assert all(lookup[spin+n] in g[idx][5] for n in same_limits)
        print(wrap,'in endpoint closure:',idx in via,'; all three limit proofs directly referenced.')
    ports=[g[k][1] for k in via if g[k][2]=='axiom']
    assert set(ports)<=set(allowed)
    assert not any(g[k][2] in ('axiom','opaque') for k in via if g[k][3].startswith('IsingCommon.'))
    print('Endpoint',root,'closure',len(via),'nodes,',sum(g[k][3].startswith('IsingCommon.') for k in via),'project nodes,',sorted(ports))
    with (dest/(paper+'.paths.txt')).open('w') as fh:
        for endpoint in required[paper]:
            idx=lookup[endpoint]
            assert idx in via,(root,endpoint,'not in endpoint closure')
            path=[endpoint]
            while via[idx] is not None:
                idx,edge=via[idx]
                path.insert(0,g[idx][1]+' -'+edge+'->')
            print(' '.join(path),file=fh)
    print(len(required[paper]),'mandatory proof paths verified')
    with (dest/(paper+'.closure.tsv')).open('w') as fh:
        print('id\tname\tkind\tmodule',file=fh)
        for i in sorted(via): print(*g[i][:4],sep='\t',file=fh)
if __name__=='__main__':
    if len(sys.argv) not in [5,6]:
        raise SystemExit('audit_graph.py ISO|UISDC path.graph.jsonl path.readback.log outdir [baseline]')
    run(sys.argv[1],Path(sys.argv[2]),Path(sys.argv[3]),Path(sys.argv[4]),len(sys.argv)>5 and sys.argv[5]=='baseline')
