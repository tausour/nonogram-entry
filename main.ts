import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const C=v=>v<.001?.001:v>.999?.999:v;
const P=t=>{const l=t.trim().split('\n'),[w,h]=l[0].split(' ').map(Number),c=s=>s==='0'?[]:s.split(' ').map(Number),r=[],o=[];for(let y=0;y<h;y++)r.push(c(l[1+y]));for(let x=0;x<w;x++)o.push(c(l[1+h+x]));return{w,h,r,o}};
function S(z){
const W=z.w,H=z.h,R=z.r,Q=z.o,N=W*H,g=new Int8Array(N).fill(-1),U=new Int32Array(H).fill(W),V=new Int32Array(W).fill(H);
let u=N,n=0,q=[],h=0,Y=0,X=0,st,cd,sb,br,df,pb,bc,ph;const T=new Int32Array(N),A=new Uint8Array(H+W),a=new Float64Array(N).fill(.5),b=new Float64Array(N).fill(.5),F=new Float64Array(2600),B=new Float64Array(2600),p=new Float64Array(72),M=new Float64Array(72),Z=new Float64Array(72);
const eq=id=>{if(!A[id]){A[id]=1;q.push(id)}};
const cq=()=>{for(let i=h;i<q.length;i++)A[q[i]]=0;q.length=0;h=0};
const bl=i=>{const r=a[i],c=b[i];return r*c/(r*c+(1-r)*(1-c))};
function sg(gi,v){if(g[gi]!==-1)return g[gi]===v;g[gi]=v;T[n++]=gi;u--;const y=(gi/W)|0,x=gi%W;U[y]--;V[x]--;eq(y);eq(H+x);return true}
function un(m){while(n>m){const gi=T[--n];g[gi]=-1;u++;const y=(gi/W)|0,x=gi%W;U[y]++;V[x]++}cq()}
function dp(ln,cl){
const k=cl.length,w=k+1,Np=ln+1,sz=(Np+1)*w;
F.fill(0,0,sz);B.fill(0,0,sz);M.fill(0,0,ln+1);Z.fill(0,0,ln+1);p[ln]=0;F[0]=1;
for(let i=0;i<=ln;i++){const v=1-p[i],o=i*w;for(let d=0;d<=k;d++){const f=F[o+d];F[o+w+d]+=f*v;if(d<k&&i+cl[d]<=ln){const t=i+cl[d];let r=f*(1-p[t]);for(let j=i;j<t&&r>0;j++)r*=p[j];if(r>0)F[(t+1)*w+d+1]+=r}}}
if(!F[Np*w+k])return false;
B[Np*w+k]=1;
for(let i=ln;i>=0;i--){const v=1-p[i],o=i*w;for(let d=0;d<=k;d++){const f=F[o+d];let y=0;const t=v*B[o+w+d];if(t>0){y+=t;Z[i]+=f*t}if(d<k&&i+cl[d]<=ln){const e=i+cl[d];let r=(1-p[e])*B[(e+1)*w+d+1];for(let j=i;j<e&&r>0;j++)r*=p[j];if(r>0){y+=r;const s=f*r;for(let j=i;j<e;j++)M[j]+=s;Z[e]+=s}}B[o+d]=y}}
return true}
function ev(rw,ix,src,dst,dm,be){
const ln=rw?W:H,cu=rw?R[ix]:Q[ix];
for(let j=0;j<ln;j++){const gi=rw?ix*W+j:j*W+ix;p[j]=g[gi]<0?(src?src[gi]:.5):g[gi]}
if(!dp(ln,cu))return-1;
let md=0;
for(let j=0;j<ln;j++){const gi=rw?ix*W+j:j*W+ix;if(g[gi]!==-1)continue;if(!M[j]){sg(gi,0);continue}if(!Z[j]){sg(gi,1);continue}if(dst){const x=M[j]/p[j],y=Z[j]/(1-p[j]);let r=x/(x+y);if(be<1){const m=r**be,n2=(1-r)**be;r=m/(m+n2)}const nv=dm*dst[gi]+(1-dm)*C(r);md=Math.max(md,Math.abs(nv-dst[gi]));dst[gi]=nv}}
return md}
function pp(){while(h<q.length){const id=q[h++];A[id]=0;const rw=id<H,ix=rw?id:id-H;if(ev(rw,ix,null,null,0,1)<0){cq();return false}}q.length=0;h=0;return true}
function bp(it,dm,cd2,ns,be){
if(cd2){if(!ns){a.fill(.5);b.fill(.5)}else{let s=ns>>>0;for(let i=0;i<N;i++){s=(s*1664525+1013904223)>>>0;const d=(s/4294967296-.5)*.04;a[i]=.5+d;b[i]=.5-d}}}
for(let t=0;t<it;t++){Y++;let md=0;for(const[rw,ou,un,src,dst]of[[1,H,U,b,a],[0,W,V,a,b]]){for(let ix=0;ix<ou;ix++){if(!un[ix])continue;const d=ev(rw,ix,src,dst,dm,be);if(d<0)return false;md=Math.max(md,d)}if(h<q.length&&!pp())return false;if(!u)return true}if(md<1e-4)break}
return true}
function fp(bd){
let ud=0,ch=true;
while(ch&&u>0&&ud<bd){ch=false;for(let i=0;i<N&&ud<bd;i++){if(g[i]!==-1)continue;const f=bl(i)>=.5?0:1;for(let k=0;k<2;k++){const v=k?1-f:f;ud++;X++;const mk=n,ok=sg(i,v)&&pp();un(mk);if(!ok){if(!(sg(i,1-v)&&pp()))return false;ch=true;break}}}}
return true}
function bk(){while(st.length){if(br>=bc)return false;const t=st.at(-1);if(!t.t){t.t=1;un(t.m);br++;if(sg(t.c,1-t.v)&&pp()){pb=false;df=u<=ph||br>=4;if(!df){cd=true;sb=1e9}return true}}else{un(t.m);st.pop()}}return false}
const SC=[[18,2,.5,16,.35,50,350,0,1],[25,3,.7,12,.4,80,500,0,.7],[30,4,.75,10,.42,100,500,1337,.5],[25,3,.65,10,.4,150,500,7331,.85],[35,5,.85,8,.45,200,500,4242,.3],[20,2,.4,20,.3,200,500,9999,1],[40,5,.9,8,.45,200,500,31337,.6],[25,3,.6,10,.4,200,500,777,.4]];
for(let y=0;y<H;y++)eq(y);
for(let x=0;x<W;x++)eq(H+x);
if(pp()){
const rm=n;
for(let ai=0;ai<8&&u>0;ai++){
const[it,wi,dm,cap,th,cb,pt,ns,be]=SC[ai];
bc=cb;ph=pt;
if(ai)un(rm);
st=[];cd=true;sb=1e9;br=0;df=false;pb=false;X=0;Y=0;
while(u>0&&Y<800){
if(u<=ph&&!pb&&X<3000){pb=true;if(!fp(Math.min(1200,3000-X))){if(!bk())break;continue}if(!u)break;if(u<=80)df=true}
if(!df){const nd=sb>=cap,mn=u>800?4:1;let db=nd;if(!db&&sb>=mn){let c2=0;for(let i=0;i<N;i++)if(g[i]===-1){const c=Math.abs(bl(i)-.5);c2=Math.max(c2,c)}db=c2<=th}if(db){if(!bp(cd?it:wi,dm,cd,ns,be)){if(!bk())break;continue}cd=false;sb=0;if(!u)break;if(u<=ph&&X<3000){pb=false;continue}}}
let bs=-1,bs2=-1/0;
for(let i=0;i<N;i++){if(g[i]!==-1)continue;const y=(i/W)|0,x=i%W,l=Math.min(U[y],V[x]),c=Math.abs(bl(i)-.5),s2=df?c-l:c-l*1e-6;if(s2>bs2){bs=i;bs2=s2}}
const v=bl(bs)>=.5?1:0;
st.push({m:n,c:bs,v,t:0});
sb++;
if(!(sg(bs,v)&&pp())){if(!bk())break}
}
if(!u)break}
}
const L2=[];
for(let y=0;y<H;y++){let t='';for(let x=0;x<W;x++)t+=g[y*W+x]===1||(g[y*W+x]<0&&bl(y*W+x)>=.5)?'#':'.';L2.push(t)}
return L2}
const ids=readdirSync(I);
for(const id of ids){const z=P(readFileSync(`${I}/${id}/puzzle.txt`,'utf8'));const lines=S(z);mkdirSync(`${O}/${id}`,{recursive:true});writeFileSync(`${O}/${id}/solution.txt`,lines.join('\n')+'\n')}
