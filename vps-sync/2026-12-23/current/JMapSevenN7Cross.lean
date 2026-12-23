import JMapSevenN7Fibre
import Q484Recovery025
import Q484Recovery037
import Q484Recovery038

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Local
open Q484.Projection.ProjectiveChart Q484.AddGraph
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem n7Cross {K I : Type} [Field K] [Fintype I]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom) (i j r : I)
    (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] (D : Standard A e ![i,j,r])
    (hz : (1 : Over.mk (fieldSpecMap K K) ⟶ A.variety).left
      (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K j) :
    let z : Over.mk (fieldSpecMap K K) ⟶ A.variety := 1
    let y₀ := fun k => ambientEval _ z hz (ratios A e ![i,j,r] 1 k)
    let v := n7_graph_variables (L := L) A e i j r
    ∃ P : I × I → I → MvPolynomial (I ⊕ (I ⊕ I)) K,
      ∀ t : n7_graph_pairs A e i j r L, ∀ a b : I,
        let X := fun k => v (.inl k) t
        let Y := fun k => v (.inr (.inl k)) t
        let Z := fun k => v (.inr (.inr k)) t
        X a * Z b - X b * Z a =
          ∑ k, MvPolynomial.eval (Sum.elim X (Sum.elim Y Z))
            (MvPolynomial.map (algebraMap K L) (P (a,b) k)) *
            (Y k - algebraMap K L (y₀ k)) := by
  classical
  intro z y₀ v
  let T := n7_graph_pairs A e i j r L
  let B := RingHom.ker (n7_chart_map (algebraMap K (T → L)) v)
  let R := MvPolynomial (I ⊕ (I ⊕ I)) K ⧸ B
  let u := fun h => Ideal.Quotient.mk B (MvPolynomial.X h)
  let X₀ := fun k => u (.inl k)
  let Y₀ := fun k => u (.inr (.inl k))
  let Z₀ := fun k => u (.inr (.inr k))
  let d := fun k => Y₀ k - algebraMap K R (y₀ k)
  have family (g : I × I) :
      ∃ P : I → MvPolynomial (I ⊕ (I ⊕ I)) K,
        ∀ (F : Type) [Field F] [Algebra K F] (φ : R →ₐ[K] F),
          φ (X₀ g.1 * Z₀ g.2 - X₀ g.2 * Z₀ g.1) =
            ∑ k, MvPolynomial.aeval (fun h => φ (u h)) (P k) * φ (d k) := by
    obtain ⟨_,_,_,_,_,_,_,cross⟩ := n7Fibre A e he i j r L D hz
    exact (cross g.1 g.2).2
  choose P hP using family
  refine ⟨P,?_⟩
  intro t a b X Y Z
  let ev : R →ₐ[K] (T → L) := Ideal.Quotient.liftₐ B
    (MvPolynomial.aeval (R := K) v) (fun _ h => h)
  let φ : R →ₐ[K] L := (Pi.evalAlgHom K (fun _ : T => L) t).comp ev
  have coord (h) : φ (u h) = v h t := by
    change (MvPolynomial.aeval (R := K) v (MvPolynomial.X h)) t = v h t
    rw [MvPolynomial.aeval_X]
  have vars : (fun h => φ (u h)) = Sum.elim X (Sum.elim Y Z) := by
    funext h
    rw [coord]
    rcases h with k | (k | k) <;> rfl
  have eq := hP (a,b) L φ
  change φ (u (.inl a) * u (.inr (.inr b)) - u (.inl b) * u (.inr (.inr a))) = _ at eq
  rw [map_sub,map_mul,map_mul,coord,coord,coord,coord,vars] at eq
  refine eq.trans (Finset.sum_congr rfl ?_)
  intro k _
  change MvPolynomial.aeval (Sum.elim X (Sum.elim Y Z)) (P (a,b) k) * φ (u (.inr (.inl k)) - algebraMap K R (y₀ k)) = _
  rw [map_sub,coord,AlgHom.commutes,MvPolynomial.eval_map,MvPolynomial.aeval_def]
  all_goals rfl

theorem n7CrossUniform {K I : Type} [Field K] [Fintype I]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom) (i j r : I)
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (D : Standard A e ![i,j,r])
    (hz : (1 : Over.mk (fieldSpecMap K K) ⟶ A.variety).left
      (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K j) {c : ℝ} (hc : 0 < c) :
    let z : Over.mk (fieldSpecMap K K) ⟶ A.variety := 1
    let y₀ := fun k => ambientEval _ z hz (ratios A e ![i,j,r] 1 k)
    let v := n7_graph_variables (L := L) A e i j r
    ∃ (P : I × I → I → MvPolynomial (I ⊕ (I ⊕ I)) L) (B δ : ℝ),
      0 < B ∧ 0 < δ ∧
      (∀ g k, ∀ m : ↥(n7_common_support P), ‖(P g k).coeff m.val‖ ≤ B) ∧
      (∀ g k, (P g k).support ⊆ n7_common_support P ∧
        ∀ m : ↥(n7_common_support P), m.val ∉ (P g k).support → (P g k).coeff m.val = 0) ∧
      ∀ t : n7_graph_pairs A e i j r L, ∀ a b : I,
        let X := fun k => v (.inl k) t
        let Y := fun k => v (.inr (.inl k)) t
        let Z := fun k => v (.inr (.inr k)) t
        let Δ := fun k => Y k - algebraMap K L (y₀ k)
        X a * Z b - X b * Z a =
          (∑ k, MvPolynomial.eval (Sum.elim X (Sum.elim Y Z)) (P (a,b) k) * Δ k) ∧
        ((∀ k, ‖X k‖ ≤ 1) → (∀ k, ‖Y k‖ ≤ 1) → (∀ k, ‖Z k‖ ≤ 1) →
          (∀ k, ‖Δ k‖ < δ) → ‖Z b‖ = 1 → c ≤ ‖X a‖ →
          (∀ m : (I ⊕ I ⊕ I) →₀ ℕ, ‖m.prod (fun h n => Sum.elim X (Sum.elim Y Z) h ^ n)‖ ≤ 1) ∧
          ‖X a * Z b - X b * Z a‖ < c ∧ c ≤ ‖Z a‖ ∧ Z a ≠ 0) := by
  classical
  intro z y₀ v
  obtain ⟨Q,hQ⟩ := n7Cross A e he i j r L D hz
  let P := fun g k => MvPolynomial.map (algebraMap K L) (Q g k)
  obtain ⟨B,hB,coeff,budget⟩ := n7_recovery025_uniform_budget p P hc
  obtain ⟨δ,hδ,small⟩ := n7_recovery037_graph_cross (p := p) P hc
  refine ⟨P,B,min δ (c/B),hB,lt_min hδ (div_pos hc hB),coeff,?_,?_⟩
  · intro g k
    have pad := n7_recovery038_zero_padding P g k (fun _ => 0)
    exact ⟨pad.1,pad.2.1⟩
  intro t a b X Y Z Δ
  have eq : X a * Z b - X b * Z a =
      ∑ k, MvPolynomial.eval (Sum.elim X (Sum.elim Y Z)) (P (a,b) k) * Δ k := hQ t a b
  refine ⟨eq,?_⟩
  intro hx hy hz' hd hb ha
  exact ⟨(small (a,b) X Y Z Δ a b hx hy hz' (fun k => (lt_min_iff.mp (hd k)).1) eq hb ha).1,
    budget (a,b) X Y Z Δ a b hx hy hz' (fun k => (lt_min_iff.mp (hd k)).2) eq hb ha⟩

end Q484.PackSeven
