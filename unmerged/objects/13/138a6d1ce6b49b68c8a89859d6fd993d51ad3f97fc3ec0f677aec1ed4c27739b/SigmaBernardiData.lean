import Q484.Signed.SigmaBernardiResult

namespace Q484.Signed
open Q484.Crystal Q484.Height Q484.Mixed Filter Topology PowerSeries
open scoped Classical
noncomputable section

local instance bernardiResultPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    (F : Subfield K) (E' : WeierstrassCurve K)
    [∀ q, TopologicalSpace (bernardiFibre W q)]

variable {W p K F E'}

set_option maxHeartbeats 10000000 in
def SigmaBernardiData.result [E'.IsElliptic] [IsAlgClosed F]
    (D : SigmaBernardiData W p K F E') (g : Kˣ →* Multiplicative K)
    (hg : NormalizedLog p.val (RingHom.id K) g) (ha' : E'.a₂ ∈ F)
    (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0) :
    SigmaBernardiResult D g h1' h3' := by
  apply Classical.choice
  letI := D.fg
  letI := D.top
  letI := D.compact
  letI := D.sep
  letI := D.disconnected
  letI := D.kernel
  letI := bernardi_curve_elliptic W D.hW K
  obtain ⟨scale,hscale,hw,P,d,L,hL,hLe,_,_,f,hf,h,hh,hμ,localData⟩ :=
    sigma_bernardi_morphism_log W p D.hW D.lift D.e D.he D.haddExp D.a D.ht
      D.complexChart D.g₀ D.cg D.dg D.f₀ D.df D.hf D.hd D.curv D.fw
      K g hg F ha' D.φ h1' h3' D.x D.y D.ev D.definedOver.1 D.definedOver.2
  refine ⟨⟨L,hL,hLe,h,⟨P,f,⟨d⟩,hf,hh⟩,⟨_,hscale⟩,⟨_,hμ⟩,?_,hw,localData⟩⟩
  exact fun he => scale.ne_zero (congrArg (fun t : F => (t : K)) he)

end
end Q484.Signed
