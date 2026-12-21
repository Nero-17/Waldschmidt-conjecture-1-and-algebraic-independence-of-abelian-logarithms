import Q484.Main.ThreeFourN7Stage
import Q484.Mixed.ReceivingVector

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj Classical NumberField
namespace Q484.ChartPhysical
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Mixed
open Q484.FourierCut Q484.Criterion Q484.Tensor Q484.Scales Q484.MovingCompare Q484.Upper Q484.Stopping Q484.Corners Q484.Compression Q484.Arch Q484.General Q484.Local Q484.ReceivingFull Q484.Smooth Q484.PositiveSection
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem threeFourMarked23 {K F L T : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Field L] [Algebra K F] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {N n : ℕ} [NeZero N]
    (place : Ideal (𝓞 K)) [place.IsMaximal] (σ : ↥(primesOverFinset place (𝓞 F)) → F →ₐ[K] L)
    (Q : vectorPoints E T F) (label : (Fin n → ZMod N) →+ vectorPoints E T F)
    (z : vectorPoints E T L) (ep : (Fin n → L) → E.ambientPoints L)
    (v : Fin n → L) (b : Ideal (𝓞 F) → Fin n → ZMod N)
    (hz : ∀ j : ℕ, (j • z).1 = ep (((j : L) / N) • v))
    (shift : ∀ w, ∀ (j : ℕ) x, receivingVector E T (σ w) (j • Q + label x) =
      j • z + receivingVector E T (σ w) (label (x + j • b w.val))) :
    let rows := (AddMonoidHom.fst _ _).comp label
    ∀ w (x : FullGrid (Fin n) N),
      receivingPoints E (σ w) (gridBlock Q.1 rows x none) =
        receivingPoints E (σ w) (gridBlock 0 rows (discShear (b w.val) x) none) +
        ep (((x.1.val : L) / N) • v) := by
  intro rows w x
  have h := congrArg Prod.fst (shift w x.1.val x.2.1)
  change receivingPoints E (σ w) (x.1.val • Q.1 + rows x.2.1) =
    (x.1.val • z).1 + receivingPoints E (σ w) (rows (x.2.1 + x.1.val • b w.val)) at h
  rw [hz, add_comm (ep _)] at h
  simp only [gridBlock, smul_zero, zero_add]
  exact h

#print axioms threeFourMarked23
end Q484.ChartPhysical
