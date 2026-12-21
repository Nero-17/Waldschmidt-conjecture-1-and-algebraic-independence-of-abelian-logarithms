import Q484.MixedFull.TowerArithmeticRegular
import Q484.ZeroTower.Points
import Q484.ZeroTower.Finite

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj Classical NumberField
namespace Q484.ZeroTower
open Q484.Geometry Q484.Division Q484.Local Q484.Readout Q484.Main
open Q484.Projection Q484.Projection.ProjectiveChart Q484.Arch Q484.Spread
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {K L ρ : Type} [Field K] [NontriviallyNormedField L] [Algebra K L]
    [Fintype ρ] {A : AbelianVariety K} {B : ℝ} {N : ℕ}

/-- In dimension zero the chart's rational base point is the identity.
The row bound at this point controls the same coefficients at every receiving place. -/
theorem recvBase [Algebra K ℂ] {I : Type} [Fintype I] (E : VectorExtension A)
    (f : A.variety.left ⟶ space I K) (i : I) {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ)
    (expE : (Fin 0 → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ep : (Fin 0 → L) → E.ambientPoints L) (v : Fin 0 → L)
    (zero : ep 0 = 0) (hU : C.U = E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i))
    (bound : ∀ Y : E.ambientPoints L, N • Y = 0 →
        inChart ((projectAmbient E L Y).toMul.left ≫ f) i →
        ∀ t : L, ‖t‖ ≤ 1 → rowBound E C.U C.coord B (Y + ep (t • v))) :
    ∀ t, ‖algebraMap K L (C.evalK base C.he t)‖ ≤ B := by
  letI : Subsingleton E.points := pointsSubsingleton E expE onto
  let Y : E.ambientPoints L := restrictPoints E.total (fieldPointArrow K L)
    (Additive.ofMul base)
  have hY : Y = 0 := by
    unfold Y
    rw [Subsingleton.elim (Additive.ofMul base : E.points) 0, map_zero]
  have hy : Y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U := by
    change base.left ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) ∈ C.U
    rw [Subsingleton.elim (α := PrimeSpectrum K) ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) ⊥]
    exact C.he
  rw [hU] at hy
  have hrow := bound Y (by rw [hY, smul_zero]) hy 0 (by simp)
  rw [zero_smul, zero, add_zero] at hrow
  obtain ⟨hmem,hval⟩ := hrow
  intro t
  rw [← C.eval_fieldPointArrow (L := L) base hmem C.he t]
  exact hval t

theorem recv [NumberField K] {F : Type} [Field F] [NumberField F] [Algebra K F]
    {E : VectorExtension A} {base : fieldSource K ⟶ E.total}
    {C : RegularChart E.total base ρ} {n p : ℕ} [NeZero N] [Fact p.Prime]
    (hsub : Subsingleton (E.ambientPoints F)) (q : E.ambientPoints F)
    (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (φ : ∀ z : ↥(receivingPlaces F v₀), receiveField F p v₀
      ((receivingIndex F v₀).symm z) →+* L)
    (isom : ∀ t x, ‖φ t x‖ = ‖x‖)
    (hbase : ∀ t a, φ t (algebraMap F (receiveField F p v₀
      ((receivingIndex F v₀).symm t)) (algebraMap K F a)) = algebraMap K L a)
    (hb : ∀ t, ‖algebraMap K L (C.evalK base C.he t)‖ ≤ B) :
    (∀ (s : Bool) (_ : ↥(receivingPlaces F v₀)) y, True →
      chartKeep C (if s then 0 else q) pureLabel y) ∧
    (∀ (w : ↥(receivingPlaces F v₀)) (s : Bool) y, True →
      ∀ (keep : chartKeep C (if s then 0 else q) pureLabel y) j t,
        ‖algebraMap F (receiveField F p v₀ ((receivingIndex F v₀).symm w))
          (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else q) pureLabel y j).toMul.left
            (keep j))‖ ≤ B) := by
  letI : Subsingleton (E.ambientPoints F) := hsub
  constructor
  · intro s w y _ j
    exact zeroTowerMem E C _
  · intro w s y _ keep j t
    rw [zeroTowerEval E C (gridBlock (if s then 0 else q) pureLabel y j) (keep j) t,
      ← isom w, hbase]
    exact hb t

#print axioms recvBase
#print axioms recv
end Q484.ZeroTower
