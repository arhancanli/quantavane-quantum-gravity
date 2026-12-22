import json,os,hashlib
D=os.path.dirname(os.path.abspath(__file__)); L=os.path.dirname(D); N=['QGDefs','QGFarkas','QGCube','QGLocal','QGGraph','QGThmA','QGCFun','QGCGraph','QGCLocal','QGCThm','QGCCheck','QGDChain','QGDGraph','QGDThm','QGDil','QGLFun','QGLGraph','QGLThm','QGWGraph','QGWStar','QGWStep','QGWImprove','QGWThm','QGEStep','QGEMax','QGEThm']
F={n:open(f'{L}/{n}.lean').read() for n in N}; print({n:hashlib.sha256(F[n].encode()).hexdigest()[:12] for n in N})
M='''"""Fresh build and kernel replay of a small Lean 4 / Mathlib development. Prints axioms and the leanchecker verdict."""
import os,subprocess,json,hashlib,time
F=json.loads(r"""@@F@@"""); N=@@N@@; T0=time.time(); W='/tmp/lp'; os.makedirs(W,exist_ok=True); os.chdir(W)
def sh(c,t=7200,show=12):
    r=subprocess.run(['bash','-c',c],capture_output=True,text=True,timeout=t); o=(r.stdout+r.stderr).strip().split('\\n'); print(f'[{time.time()-T0:.0f}s] exit {r.returncode}: {c[:110]}',flush=True); [print('   ',l[:300]) for l in o[-show:]]; print(end='',flush=True); return r.returncode
os.environ['PATH']=os.path.expanduser('~/.elan/bin')+':'+os.environ['PATH']
sh('free -g | head -2; nproc; df -h /tmp | tail -1'); sh('curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain leanprover/lean4:v4.35.0')
open('lean-toolchain','w').write('leanprover/lean4:v4.35.0\\n')
open('lakefile.toml','w').write('name = "lp"\\nversion = "0.1.0"\\ndefaultTargets = ["QG"]\\n\\n[[require]]\\nname = "mathlib"\\ngit = "https://github.com/leanprover-community/mathlib4"\\nrev = "56a005855ea17e0b0958f73ec801ae140b0a1679"\\n\\n[[lean_lib]]\\nname = "QG"\\nroots = '+json.dumps(N)+'\\n')
for n in N: open(n+'.lean','w').write(F[n]); print(n,hashlib.sha256(F[n].encode()).hexdigest())
a=sh('lake update 2>&1 | tail -5'); b=sh('lake exe cache get 2>&1 | tail -4'); c=sh('lake build 2>&1 | tail -40',show=40)
open('Ax.lean','w').write('import QGThmA\\nimport QGCCheck\\nimport QGDThm\\nimport QGDil\\nimport QGLThm\\nimport QGWThm\\nimport QGEThm\\n'+'\\n'.join('#print axioms '+x for x in ('QG.theoremA','QG.corollaryA','QG.at_least_four','QGC.theoremC','QGC.theoremC_graph','QGC.theoremC_card','QGD.theoremD','QGD.width_two','QGD.three_incomparable_negatives','QGL.theoremL','QGL.two_incomparable_negatives','QGW.theoremW','QGW.corollaryW','QGW.atMostOneLoop_iff','QGE.theoremE','QGE.three_incomparable_separating','QGE.extraction'))+'\\n#check @QG.theoremA\\n#check @QGC.theoremC\\n#check @QGD.theoremD\\n#check @QGL.theoremL\\n#check @QGW.theoremW\\n#check @QGW.corollaryW\\n#check @QGE.theoremE\\n')
d=sh('lake env lean Ax.lean',show=130); sh('grep -nE "sorry|native_decide|^axiom" Q*.lean | head; echo forbidden-word scan done')
e=sh('which leanchecker || ls $(lean --print-prefix)/bin'); f=sh('lake env leanchecker '+' '.join(N)+'; echo leanchecker exit $?',t=18000,show=20)
print('SUMMARY update',a,'cache',b,'build',c,'axioms',d,'leanchecker',f,f'{time.time()-T0:.0f}s',flush=True)
'''
assert not any(w in ''.join(F.values()) for w in ('/Users','arhan','quantavane')),'private text in the sources'
assert '"""' not in json.dumps(F)
open(D+'/push/run.py','w').write(M.replace('@@F@@',json.dumps(F)).replace('@@N@@',repr(N)))
json.dump({"id":"arhancanli12/qv-qg-replay-2212","title":"qv qg replay 2212","code_file":"run.py","language":"python","kernel_type":"script","is_private":True,"enable_gpu":True,"enable_tpu":False,"enable_internet":True,"dataset_sources":[],"competition_sources":[],"kernel_sources":[]},open(D+'/push/kernel-metadata.json','w'),indent=1)
