import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
import{join}from'node:path';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
let D=0;
const L=x=>x<.001?.001:x>.999?.999:x;
const V=(m,p)=>L(m*(1-p)/(m*(1-p)+(1-m)*p+1e-300));
const P=t=>{const l=t.trim().split('\n'),[w,h]=l[0].trim().split(/\s+/).map(Number),c=s=>s.trim()==='0'?[]:s.trim().split(/\s+/).map(Number),r=[],o=[];for(let y=0;y<h;y++)r.push(c(l[1+y]));for(let x=0;x<w;x++)o.push(c(l[1+h+x]));return{w,h,rows:r,cols:o}};
const X=(A,K)=>{const W=K+1,S=(A+1)*W,f=new Uint8Array(S),g=new Uint8Array(S),b=new Uint8Array(S),s=new Uint8Array(S),d=new Uint8Array(A+1);return(n,c,k,p)=>{const q=c.length,w=q+1,L2=(n+1)*w;f.fill(0,0,L2);g.fill(0,0,L2);b.fill(0,0,L2);s.fill(0,0,L2);d[0]=0;for(let i=0;i<n;i++)d[i+1]=d[i]+(k[i]===0?1:0);const F=(s,l)=>s+l<=n&&d[s+l]-d[s]===0;f[0]=1;for(let i=0;i<n;i++){if(k[i]!==1)for(let j=0;j<=q;j++)if(f[i*w+j]||g[i*w+j])f[(i+1)*w+j]=1;for(let j=0;j<q;j++)if(f[i*w+j]&&F(i,c[j]))g[(i+c[j])*w+j+1]=1}b[n*w+q]=1;for(let i=n-1;i>=0;i--){if(k[i]!==1)for(let j=0;j<=q;j++)if(b[(i+1)*w+j]||s[(i+1)*w+j])b[i*w+j]=1;for(let j=0;j<q;j++)if(F(i,c[j])&&b[(i+c[j])*w+j+1])s[i*w+j]=1}if(!f[n*w+q]&&!g[n*w+q])return false;for(let j=0;j<n;j++){let v=0;for(let e=0;e<=q;e++)if((f[j*w+e]||g[j*w+e])&&(b[(j+1)*w+e]||s[(j+1)*w+e])){v=2;break}p[j]=v}for(let e=0;e<q;e++){const z=c[e];for(let t=0;t+z<=n;t++){if(!f[t*w+e]||!F(t,z))continue;const y=t+z,ok=y===n?e+1===q:k[y]!==1&&(b[(y+1)*w+e+1]||s[(y+1)*w+e+1]);if(ok)for(let j=t;j<y;j++)p[j]|=1}}return true}};
const E=(n,c,k,cap)=>{const q=c.length,m=new Array(q+1).fill(0);for(let b=q-1;b>=0;b--)m[b]=m[b+1]+c[b]+(b+1<q?1:0);const o=[],r=(b,p,s)=>{if(o.length>cap)return;if(b===q){for(let j=p;j<n;j++)if(k[j]===1)return;o.push(s);return}const z=c[b];for(let t=p;t+m[b]<=n;t++){let f=true;for(let j=p;j<t;j++)if(k[j]===1){f=false;break}if(!f)break;let g=true;for(let j=t;j<t+z;j++)if(k[j]===0){g=false;break}if(!g)continue;if(b+1<q&&k[t+z]===1)continue;r(b+1,t+z+1,s|((1n<<BigInt(z))-1n)<<BigInt(t));if(o.length>cap)return}};r(0,0,0n);return o.length>cap?null:o};
const F=(n,c,p,o)=>{const k=c.length,w=k+1,F2=new Float64Array((n+1)*w),G=new Float64Array((n+1)*w),B=new Float64Array((n+1)*w),Q=(s,l)=>{let v=1;for(let t=s;t<s+l;t++)v*=p[t];return v};F2[0]=1;for(let i=0;i<n;i++)for(let b=0;b<=k;b++){const f=F2[i*w+b],g=G[i*w+b];if(f){F2[(i+1)*w+b]+=f*(1-p[i]);if(b<k&&i+c[b]<=n)G[(i+c[b])*w+b+1]+=f*Q(i,c[b])}if(g)F2[(i+1)*w+b]+=g*(1-p[i])}const Z=F2[n*w+k]+G[n*w+k];if(!(Z>0))return false;B[n*w+k]=1;for(let i=n-1;i>=0;i--)for(let b=0;b<=k;b++){let v=(1-p[i])*B[(i+1)*w+b];if(b<k&&i+c[b]<=n){const e=i+c[b],s=e===n?(b+1===k?1:0):(1-p[e])*B[(e+1)*w+b+1];v+=Q(i,c[b])*s}B[i*w+b]=v}for(let j=0;j<n;j++)o[j]=0;for(let b=0;b<k;b++){const z=c[b];for(let s=0;s+z<=n;s++){const f=F2[s*w+b];if(!f)continue;const e=s+z,u=e===n?(b+1===k?1:0):(1-p[e])*B[(e+1)*w+b+1];if(!u)continue;const g=f*Q(s,z)*u/Z;for(let j=s;j<e;j++)o[j]+=g}}return true};
function S(z){
const W=z.w,H=z.h,R=z.rows,Q=z.cols,N=W*H,g=new Int8Array(N).fill(-1);
let K=0;for(const c of R)K=Math.max(K,c.length);for(const c of Q)K=Math.max(K,c.length);
const T=X(Math.max(W,H),K),k=new Int8Array(Math.max(W,H)),s=new Uint8Array(Math.max(W,H));
const b=new Float64Array(N).fill(.5),a=new Float64Array(N).fill(.5),e=new Float64Array(N).fill(.5),f=new Float64Array(N),d=new Float64Array(N),p=new Float64Array(Math.max(W,H)),m=new Float64Array(Math.max(W,H));
const A=new Uint8Array(H),B=new Uint8Array(W);
let q=[],h=0;
const en=id=>{if(id<H){if(!A[id]){A[id]=1;q.push(id)}}else if(!B[id-H]){B[id-H]=1;q.push(id)}};
for(let y=0;y<H;y++)en(y);for(let x=0;x<W;x++)en(H+x);
const rr=y=>{for(let x=0;x<W;x++)k[x]=g[y*W+x]};
const cc=x=>{for(let y=0;y<H;y++)k[y]=g[y*W+x]};
const prop=()=>{while(h<q.length){const id=q[h++],rw=id<H,ix=rw?id:id-H,n=rw?W:H,cl=rw?R[ix]:Q[ix];if(rw){rr(ix);A[ix]=0}else{cc(ix);B[ix]=0}if(!T(n,cl,k,s))return false;for(let j=0;j<n;j++){const v=s[j];if(v===0)return false;if(v===3)continue;const gi=rw?ix*W+j:j*W+ix;if(g[gi]!==-1)continue;g[gi]=v===1?1:0;if(rw)en(H+j);else en(j)}}q.length=0;h=0;return true};
const unk=()=>{let u=0;for(let i=0;i<N;i++)if(g[i]===-1)u++;return u};
const snap=()=>({g:g.slice(),A:A.slice(),B:B.slice(),q:q.slice(h)});
const rest=o=>{g.set(o.g);A.set(o.A);B.set(o.B);q=o.q.slice();h=0};
const set=(i,v)=>{g[i]=v;en((i/W)|0);en(H+i%W)};
const bp=()=>{for(let i=0;i<N;i++)b[i]=g[i]===-1?.5:g[i];let md=0;for(let it=0;it<20;it++){for(let y=0;y<H;y++){for(let x=0;x<W;x++)p[x]=g[y*W+x]===-1?L(e[y*W+x]):g[y*W+x];if(!F(W,R[y],p,m))return false;for(let x=0;x<W;x++){if(g[y*W+x]===-1)m[x]=V(m[x],p[x]);f[y*W+x]=m[x]}}for(let x=0;x<W;x++){for(let y=0;y<H;y++)p[y]=g[y*W+x]===-1?L(a[y*W+x]):g[y*W+x];if(!F(H,Q[x],p,m))return false;for(let y=0;y<H;y++){if(g[y*W+x]===-1)m[y]=V(m[y],p[y]);d[y*W+x]=m[y]}}md=0;for(let i=0;i<N;i++){if(g[i]!==-1)continue;const nr=.5*a[i]+.5*f[i],nc=.5*e[i]+.5*d[i];md=Math.max(md,Math.abs(nr-a[i]),Math.abs(nc-e[i]));a[i]=nr;e[i]=nc;b[i]=nr*nc/(nr*nc+(1-nr)*(1-nc)+1e-300)}if(md<1e-4)break}return true};
let Z=[],zp=0,ls=true,CB=true,br=0,pu=0,bt=0,dc=0,ds=0,bb=0,bc=false;
const st=[];
const rel=()=>{Z=[];for(let i=0;i<N;i++)if(g[i]===-1)Z.push(i);Z.sort((x,y)=>Math.abs(b[y]-.5)-Math.abs(b[x]-.5)||x-y);zp=0;ls=false};
const ref=()=>{if(CB){a.fill(.5);e.fill(.5);CB=false}if(!bp())return false;br++;rel();return true};
const alm=(r,i,m2)=>{const n=r?W:H;for(let j=0;j<n;j++){const v=(m2>>BigInt(j))&1n?1:0,gi=r?i*W+j:j*W+i;if(g[gi]===-1){g[gi]=v;if(r)en(H+j);else en(j)}}};
const alt=(d,i)=>{if(d.k==='c')set(d.c,d.a[i]);else alm(d.r,d.l,d.a[i]);return prop()};
const back=()=>{while(st.length){if(bt-bb>=2000){bc=true;return false}const d=st[st.length-1];if(d.i+1<d.a.length){d.i++;rest(d.s);bt++;if(alt(d,d.i)){CB=true;return true}continue}st.pop()}return false};
const dcel=(c,v)=>{const d={k:'c',c,a:[v,1-v],i:0,s:snap()};st.push(d);dc++;if(alt(d,0))return true;return back()};
const dlin=(r,i,pl)=>{const d={k:'l',r,l:i,a:pl,i:0,s:snap()};st.push(d);dc++;if(alt(d,0))return true;return back()};
const lu=(r,i)=>{let u=0;if(r){const o=i*W;for(let x=0;x<W;x++)if(g[o+x]===-1)u++}else for(let y=0;y<H;y++)if(g[y*W+i]===-1)u++;return u};
const nxB=()=>{for(;;){if(ds>=25){ds=0;if(br>=80)return null;if(!ref())return -1;continue}if(ls)rel();while(zp<Z.length){const i=Z[zp++];if(g[i]===-1&&Math.abs(b[i]-.5)>.4){ds++;return{k:'c',c:i,v:b[i]>.5?1:0}}}if(br>=80)return null;if(!ref())return -1;ds=0}};
const nxH=()=>{let r2=true,bi=0,bu=Infinity;for(let y=0;y<H;y++){const u=lu(true,y);if(u>0&&u<bu){bu=u;r2=true;bi=y}}for(let x=0;x<W;x++){const u=lu(false,x);if(u>0&&u<bu){bu=u;r2=false;bi=x}}if(bu===Infinity)return null;const n=r2?W:H,cl=r2?R[bi]:Q[bi];if(r2)rr(bi);else cc(bi);const u=unk();if(bu<=8||u<=60){const pl=E(n,cl,k,256);if(pl){const sc=pl.map(m2=>{let s=0;for(let j=0;j<n;j++){const gi=r2?bi*W+j:j*W+bi,bl=b[gi];s+=(m2>>BigInt(j))&1n?bl:1-bl}return[s,m2]});sc.sort((x,y)=>y[0]-x[0]||(x[1]<y[1]?-1:x[1]>y[1]?1:0));return{k:'l',r:r2,i:bi,p:sc.map(([,m2])=>m2)}}}let c=-1,bf=-1;for(let j=0;j<n;j++)if(k[j]===-1){const gi=r2?bi*W+j:j*W+bi,cf=Math.abs(b[gi]-.5);if(cf>bf){bf=cf;c=gi}}return{k:'c',c,v:b[c]>=.5?1:0}};
const srch=(hy,cap,gc)=>{let nd=0;bb=bt;bc=false;while(nd<cap){if(unk()===0)return 0;let b3;if(!hy){b3=nxB();if(b3===-1){if(!back())return bc?1:2;continue}if(!b3)return 1}else{if(gc!==undefined&&D>=gc)return 1;b3=nxH();if(!b3)return 1}nd++;if(hy)D++;const ok=b3.k==='c'?dcel(b3.c,b3.v):dlin(b3.r,b3.i,b3.p);if(!ok)return bc?1:2;if(unk()===0)return 0}return 1};
const probe=()=>{let ch=false;const o=[];for(let i=0;i<N;i++)if(g[i]===-1)o.push(i);o.sort((x,y)=>Math.abs(b[y]-.5)-Math.abs(b[x]-.5)||x-y);for(const i of o){if(g[i]!==-1)continue;if(pu>=2000)return ch?0:1;pu++;let s2=snap();set(i,1);const f1=prop();rest(s2);if(!f1){set(i,0);if(!prop())return 2;ch=true;continue}pu++;s2=snap();set(i,0);const f2=prop();rest(s2);if(!f2){set(i,1);if(!prop())return 2;ch=true}}return ch?0:1};
let sv=false,dd=false;
if(prop()){
let lu2=unk();
for(let al=0;al<4&&!sv&&!dd;al++){
const r=srch(false,2000);
if(r===0){sv=true;break}
if(r===2){dd=true;break}
let pr2=false,cn=0;
bb=bt;bc=false;
for(;;){
const pr=probe();
if(pr===2){cn++;if(cn>200||bc)break;if(!back()){if(!bc)dd=true;break}pr2=true;continue}
if(pr===1)break;
pr2=true;
if(unk()===0){sv=true;break}
}
if(sv||dd)break;
if(!pr2&&unk()>=lu2)break;
lu2=unk();
}
if(!sv&&!dd)sv=srch(true,3000,6000)===0;
}
return{g,solved:sv};
}
const ids=readdirSync(I).sort();
for(const id of ids){
const z=P(readFileSync(join(I,id,'puzzle.txt'),'utf8'));
const{g}=S(z);
const L2=[];
for(let y=0;y<z.h;y++){let s='';for(let x=0;x<z.w;x++)s+=g[y*z.w+x]===1?'#':'.';L2.push(s)}
mkdirSync(join(O,id),{recursive:true});
writeFileSync(join(O,id,'solution.txt'),L2.join('\n')+'\n');
}
