import JMapSevenN7ActualFibreTransport
import JMapSevenN7UniversalFibreRepair

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Local
open Q484.Projection.ProjectiveChart Q484.AddGraph
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private theorem n7FibreMinor {K I H : Type} [Field K] [Fintype I] [Fintype H]
    (B : Ideal (MvPolynomial H K)) (X Y Z : I → MvPolynomial H K ⧸ B)
    (y : I → K) (i p r : I) :
    let R := MvPolynomial H K ⧸ B
    let d := fun k => Y k - algebraMap K R (y k)
    let J := Ideal.span (Set.range d)
    let Q := Ideal.Quotient.mk J
    IsUnit (Q (Z i)) → (∀ k, Q (Z i) * Q (X k) = Q (Z k)) →
    X p * Z r - X r * Z p ∈ J ∧
    ∃ P : I → MvPolynomial H K, ∀ (F : Type) [Field F] [Algebra K F] (φ : R →ₐ[K] F),
      φ (X p * Z r - X r * Z p) = ∑ k, MvPolynomial.aeval
        (fun h => φ (Ideal.Quotient.mk B (MvPolynomial.X h))) (P k) * φ (d k) := by
  intro R d J Q unit hz
  let A : Ideal (MvPolynomial I K) := ⊥
  let lift := fun v : I → R => Ideal.Quotient.liftₐ A (MvPolynomial.aeval v)
    (by intro a ha; rw [show a = 0 from Ideal.mem_bot.mp ha, map_zero])
  let f := lift Y
  let g := lift (fun k => algebraMap K R (y k))
  have hd : (fun k => f (Ideal.Quotient.mk A (MvPolynomial.X k)) -
      g (Ideal.Quotient.mk A (MvPolynomial.X k))) = d := by
    funext k
    change MvPolynomial.aeval Y (MvPolynomial.X k) -
      MvPolynomial.aeval (fun j => algebraMap K R (y j)) (MvPolynomial.X k) = d k
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    all_goals rfl
  have expansion := n7_repaired_fibre_fixed_expansion A B f g X Z p r
  dsimp only at expansion
  rw [hd] at expansion
  obtain ⟨u,hu⟩ := unit
  have result := expansion (fun _ k => Q (X k)) 1 u
    (fun k => (one_mul (Q (X k))).symm)
    (fun k => by
      change Q (Z k) = ↑u * Q (X k)
      rw [hu,hz])
  obtain ⟨hm, P, hP⟩ := result.2
  refine ⟨hm, P, ?_⟩
  intro F _ _ φ
  rw [hP F φ]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun t : R => MvPolynomial.aeval
    (fun h => φ (Ideal.Quotient.mk B (MvPolynomial.X h))) (P k) * φ t) (congrFun hd k)

theorem n7Fibre {K I : Type} [Field K] [Fintype I]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom) (i j r : I)
    (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] (D : Standard A e ![i,j,r])
    (hz : (1 : Over.mk (fieldSpecMap K K) ⟶ A.variety).left
      (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K j) :
    let B := RingHom.ker (n7_chart_map (algebraMap K (n7_graph_pairs A e i j r L → L))
      (n7_graph_variables (L := L) A e i j r))
    let R := MvPolynomial (I ⊕ (I ⊕ I)) K ⧸ B
    let coords := fun t => Ideal.Quotient.mk B (MvPolynomial.X t)
    let X := fun k => coords (.inl k)
    let Y := fun k => coords (.inr (.inl k))
    let Z := fun k => coords (.inr (.inr k))
    let z : Over.mk (fieldSpecMap K K) ⟶ A.variety := 1
    let y₀ := fun k => ambientEval _ z hz (ratios A e ![i,j,r] 1 k)
    let d := fun k => Y k - algebraMap K R (y₀ k)
    let J := Ideal.span (Set.range d)
    let Q := Ideal.Quotient.mk J
    y₀ j = 1 ∧ Q (X r) * Q (Z i) = 1 ∧ IsUnit (Q (X r)) ∧ IsUnit (Q (Z i)) ∧
    (∀ k, Q (X r) * Q (Z k) = Q (X k)) ∧
    (∀ k, Q (Z i) * Q (X k) = Q (Z k)) ∧
    (∃ u : (R ⧸ J)ˣ, ↑u = Q (Z i) ∧ ↑(u⁻¹) = Q (X r) ∧
      ∀ k, Q (Z k) = ↑u * Q (X k)) ∧
    ∀ p q, X p * Z q - X q * Z p ∈ J ∧
      ∃ P : I → MvPolynomial (I ⊕ (I ⊕ I)) K,
        ∀ (F : Type) [Field F] [Algebra K F] (φ : R →ₐ[K] F),
          φ (X p * Z q - X q * Z p) = ∑ k, MvPolynomial.aeval
            (fun h => φ (coords h)) (P k) * φ (d k) := by
  intro B R coords X Y Z z y₀ d J Q
  obtain ⟨diag,one,ux,uz,hx,hz'⟩ := n7ActualFibreTransport A e he i j r L D hz
  let u : (R ⧸ J)ˣ := ⟨Q (Z i),Q (X r),by rw [mul_comm (Q (Z i)) (Q (X r))]; exact one,one⟩
  exact ⟨diag,one,ux,uz,hx,hz',⟨u,rfl,rfl,fun k => (hz' k).symm⟩,
    fun p q => n7FibreMinor B X Y Z y₀ i p q uz hz'⟩

#print axioms n7Fibre
end Q484.PackSeven
