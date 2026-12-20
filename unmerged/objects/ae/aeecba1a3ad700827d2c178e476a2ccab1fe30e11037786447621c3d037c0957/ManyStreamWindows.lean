import Q484.JointCrystal.ManyStreamReduction
import Q484.JointCrystal.ManyReductionMove
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General
open Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter Finset
open Q484.SingleCrystal Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

theorem ManyStreamModels.windows {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {e : (Words ι m)} {x : (Words ι m) → ℂ} {initial : Set ((Words ι m) → ℤ)} {k p b d : ℕ}
    {j q : ℕ → ℕ} {P : ℕ → Finset ℕ} [inst : ∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e x initial k p b d r (j r) (q r) (P r))
    (hb : 0 < b)
    {K : Type} [Field K] [NumberField K]
    {Ω : Type} [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [Normal K Ω]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    (C : ManyStreamModels betti e x initial k b d j q P) (hk : 0 < k)
    (hg : ∀ᶠ l in cofinite, GoodPlace betti l) (hd : d = Fintype.card (Words ι m))
    (full : ∀ᶠ r in atTop, P r = primeWindowSet (window b r (j r)))
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ) :
    ManyReductionWindows betti x initial b d j := by
  intro tests
  refine ManyStreamModels.reduction sel tests hg hd (δ:=1) one_pos le_rfl ?_ hb betti C hk planes
  filter_upwards [full] with r hr
  simp [hr]

#print axioms ManyStreamModels.windows
end Q484.JointCrystal
