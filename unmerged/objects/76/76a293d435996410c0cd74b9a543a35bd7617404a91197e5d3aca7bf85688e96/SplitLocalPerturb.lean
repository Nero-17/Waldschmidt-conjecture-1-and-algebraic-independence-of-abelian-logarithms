import Q484.SignedFull.SplitLocalModel
import Q484.CompareFull.LocalModel
namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

variable {F G : Type} [Field F] [Group G] [Fintype G] [DecidableEq G]


variable {k d m : ℕ} [NeZero (m^k)]
local notation "β" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × β)
local notation "A₀" => (JetIndex d (jetOrder m) × G)


theorem LocalModel.perturb
    {D E : ℝ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
    {direction : (Fin k → Fin d) → ℂ} {τ : F →+* ℂ}
    {q : R₀ → G → Fin d → ZMod (m^k)} {χ : R₀ → G → G →* Fˣ}
    {h₀ : (Fin k → Fin d) → F} {ζ : F}
    {left : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F}
    (model : LocalModel D E target power K Cside C g direction τ q χ h₀ ζ left)

    {K₁ : ℝ} (new : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F)
    (hfee : ∀ r u, (((new r u).map τ - (left r u).map τ).rank : ℝ) ≤
      K₁*((smoothR m)^30)⁻¹*Fintype.card A₀) :
    LocalModel D E target power (K+K₁) Cside C g direction τ q χ h₀ ζ new := by
  obtain ⟨κ,M,V,B,Cell,cell,mat,hζ,hDM,hem,hdir,hM,hV,hB,hside,hdiam,hcell,hmat,hleft⟩ := model
  refine ⟨κ,M,V,B,Cell,cell,mat,hζ,hDM,hem,hdir,hM,hV,hB,hside,hdiam,hcell,hmat,?_⟩
  intro r u U W
  obtain ⟨L,err,he,hl,herr⟩ := hleft r u
  let change := (new r u).map τ - (left r u).map τ
  refine ⟨change+L,err,?_,?_,herr⟩
  · change (left r u).map τ - U * mat r u * W = L+err at he
    rw [add_assoc,← he]
    unfold change
    abel
  · have hr : ((change+L).rank:ℝ) ≤ (change.rank:ℝ) + L.rank := by
      exact_mod_cast Q484.Tensor.rankSumBound change L
    refine hr.trans ((add_le_add (hfee r u) hl).trans ?_)
    rw [add_comm K K₁,add_mul,add_mul]

end Q484.CompareFull.Split


