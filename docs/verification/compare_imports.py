"""Compare generated declarations under the two manuscript import orders."""
import csv, re, subprocess, tempfile
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O to enable all checks.")
V = Path(__file__).resolve().parent

def rows(path):
    with path.open(encoding="utf8") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))

def generated_prints(directory):
    results=[]
    for p in ['ISO','UISDC']:
        s=(directory/('readback-Generated'+p+'.log')).read_text()
        blocks={m[1]:m[2] for m in re.finditer(r'^GENERATED_BEGIN\|([^\n]+)\n(.*?)^GENERATED_END\|\1\n',s,re.M|re.S)}
        assert len(blocks)==12
        assert list(blocks)==[x['name'] for x in rows(V/'import-origins.tsv')]
        for n,b in blocks.items():
            assert '⋯' not in b and 'axioms' in b and 'theorem '+n in b,n
        results.append(blocks)
    assert results[0]==results[1]
    print('All 12 generated-helper type, axiom and proof printouts coincide.')

with tempfile.TemporaryDirectory() as tmp:
    directory = Path(tmp)
    for project, suffix in [('isotropic', 'ISO'), ('anisotropic', 'UISDC')]:
        with (directory / f'readback-Generated{suffix}.log').open('w') as log:
            subprocess.run(['lake', 'env', 'lean', '-j1', '-DwarningAsError=true',
                            V / 'readback' / f'Generated{suffix}.lean'],
                           cwd=V.parents[1] / 'lean' / project, stdout=log, check=True)
    generated_prints(directory)
