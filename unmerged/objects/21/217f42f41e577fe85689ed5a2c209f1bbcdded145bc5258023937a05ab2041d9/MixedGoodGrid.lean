import Q484.Mixed.MixedGoodRows
import Q484.MixedFull.GridBadRows
import Q484.General.MarkAutomorphism
import Q484.Readout.GridTube

open CategoryTheory AlgebraicGeometry NormedSpace
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.Geometry Q484.Division Q484.Readout Q484.Projection.ProjectiveChart Q484.Local Q484.Main

set_option maxHeartbeats 1800000

theorem mixed_good_grid {K Ω L I : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    [Fintype I] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    [IsAlgClosed L] [CompleteSpace L] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (fw : geometricIntersectionInput K L)
    (i : I) (hn : Nonempty (f ⁻¹ᵁ U K i)) (g : ℕ) (hg : 0 < g)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g) :
    ∃ C : ℕ, ∀ {d N : ℕ} [NeZero N] (_ : d = 2*g) (_ : ¬ p ∣ N)
      {T : Type} [Fintype T] (D : IntermediateField K Ω) (σ : D →ₐ[K] L)
      (label : (Fin d ⊕ T → ZMod N) →+ vectorPoints E T D)
      (expE : (Fin d → ℂ) →+ fieldRows E.total ℂ),
      (∀ z, expE z = 0 ↔ ∀ a, ∃ n : ℤ, z a = n) →
      (∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
        (vectorTower E T D Ω (label w)) = periodValue (complexProductExp expE) N w) →
      ∀ (Q : vectorPoints E T D) (z : vectorPoints E T L)
      (v : Fin d → L) (expA : (Fin d → L) → E.ambientPoints L)
      (V : E.total.left.Opens) {J : Type} (X : J → Γ(E.total.left,V)) (H : ℝ),
      expA 0 = 0 →
      (∀ Y : E.ambientPoints L, N • Y = 0 →
        inChart ((projectAmbient E L Y).toMul.left ≫ f) i →
        ∀ t : L, ‖t‖ ≤ 1 → rowBound E V X H (Y + expA (t • v))) →
      ∀ (b : Fin d ⊕ T → ZMod N),
      (∀ j : ℕ, (j • z).1 = expA (((j : L) / (N : L)) • v)) →
      (∀ (j : ℕ) x, receivingVector E T σ (j • Q + label x) =
        j • z + receivingVector E T σ (label (x + j • b))) →
      ∃ bad : Finset (FullGrid (Fin d ⊕ T) N),
        bad.card * N^2 ≤ (Fintype.card (Fin d ⊕ T) + 1) * (2*C) *
          Nat.card (FullGrid (Fin d ⊕ T) N) ∧
        ∀ x ∉ bad, ∀ a : Option (Fin d ⊕ T),
          rowBound E V X H (receivingVector E T σ (gridBlock 0 label x a)).1 ∧
          rowBound E V X H (receivingVector E T σ
            (gridBlock 0 label (Q484.General.markAddEquiv b x) a)).1 ∧
          rowBound E V X H (receivingVector E T σ (gridBlock Q label x a)).1 := by
  obtain ⟨C,hC⟩ := mixed_good_rows (Ω := Ω) (p := p) E f fw i hn g hg hdim
  refine ⟨C,?_⟩
  intro d N inst hd hp T _ D σ label expE ker hl Q z v expA V J X H h0 bound b hz shift
  choose B hb good using fun j : Fin N =>
    hC hd hp D σ label expE ker hl Q z v expA V X H h0 bound j.val b (hz j.val) (shift j.val)
  obtain ⟨bad,hbad,rows⟩ := fullGrid_bad_rows B hb
  refine ⟨bad,hbad,?_⟩
  intro x hx a
  obtain ⟨center,rest⟩ := rows x hx
  rw [Q484.General.markAddEquiv_apply]
  cases a with
  | none =>
    simpa only [gridBlock, smul_zero, zero_add] using good x.1 x.2.1 center
  | some j =>
    have h := (good 0 (x.2.2 j) (rest j)).1
    exact ⟨h,h,h⟩

end Q484.Mixed
