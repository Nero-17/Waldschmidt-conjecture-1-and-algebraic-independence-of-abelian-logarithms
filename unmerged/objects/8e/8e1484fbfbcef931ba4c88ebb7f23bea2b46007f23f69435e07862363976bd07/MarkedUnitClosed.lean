import Q484.HeightFull.MarkedUnitGraph
import Q484.AddGraph.ClosedGen

namespace Q484.Height.MarkedUnit
open CategoryTheory AlgebraicGeometry Q484.Geometry
open NumberField Filter MvPolynomial Real
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 800000

variable {K T : Type} [Field K]

noncomputable def graphCoord (U : Over (Spec (.of K)))
    (m : U.left ⟶ Spec (.of (MvPolynomial T K))) (i : T) : Γ(U.left, ⊤) :=
  m.appTop ((Scheme.ΓSpecIso (.of (MvPolynomial T K))).inv (X i))

theorem graph_surjective (U : Over (Spec (.of K)))
    (m : U.left ⟶ Spec (.of (MvPolynomial T K))) [IsClosedImmersion m]
    (hm : m ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial T K))) = U.hom) :
    Function.Surjective (MvPolynomial.aeval (R := K) (graphCoord U m)) := by
  apply Q484.AddGraph.closedGen U m hm (fun i => MvPolynomial.X i)
  have he : MvPolynomial.aeval (R := K) (fun i : T => (X i : MvPolynomial T K)) =
      AlgHom.id K (MvPolynomial T K) := by
    ext i
    simp
  rw [he]
  exact fun a => ⟨a,rfl⟩

variable {I D J : Type} [NumberField K] [Fintype D] [Finite J]

theorem geometric_row {G : Type} [AddCommGroup G] (C : MvPolynomial Unit K)
    (U : J → Over (Spec (.of K)))
    (m : ∀ j, (U j).left ⟶ Spec (.of (MvPolynomial (I ⊕ D ⊕ D) K)))
    [∀ j, IsClosedImmersion (m j)]
    (hm : ∀ j, m j ≫ Spec.map (CommRingCat.ofHom
      (algebraMap K (MvPolynomial (I ⊕ D ⊕ D) K))) = (U j).hom)
    (s : ∀ j, Γ((U j).left, ⊤)ˣ)
    (B : FinitePlace K → ℝ) (hB : ∀ᶠ v in cofinite, B v = 0) :
    ∃ (M : ℕ) (loss : FinitePlace K → ℝ), (∀ᶠ v in cofinite, loss v = 0) ∧
      ∀ (v : FinitePlace K) (L : Type) [NormedField L] [IsUltrametricDist L] [Algebra K L],
      (∀ z : K, ‖algebraMap K L z‖ = v z) →
      ∀ (chart : G → J) (t : J → G → Lˣ) (Y₀ : G),
      (∀ (Y : G) (N a : ℕ), 0 < N → a ≤ N → N • Y = a • Y₀ →
        |log ‖(t (chart Y) Y : L)‖| ≤ B v) →
      ∀ (Y : G) (N a : ℕ), 0 < N → a ≤ N → N • Y = a • Y₀ →
      ∀ (z : I → L), (∀ i, ‖z i‖ ≤ 1) → ∀ (x y : D → L),
      (∀ i, y i ^ 2 = aeval (fun _ => x i) C) →
      ∀ (pt : Over.mk (fieldSpecMap K L) ⟶ U (chart Y)),
      let ev := ambientEval ⊤ pt (by simp)
      (∀ i, ev (graphCoord (U (chart Y)) (m (chart Y)) i) = Sum.elim z (Sum.elim x y) i) →
      ∀ (u : Lˣ), (u : L) = ↑(t (chart Y) Y) * ev ↑(s (chart Y)) →
      log (max 1 (max ‖(u : L)‖ ‖(↑u⁻¹ : L)‖)) ≤ loss v + M * rowLambda x := by
  obtain ⟨M,loss,hl,h⟩ := model_row (G := G) C (fun j => Γ((U j).left, ⊤))
    (fun j => MvPolynomial.aeval (R := K) (graphCoord (U j) (m j)))
    (fun j => graph_surjective (U j) (m j) (hm j)) s B hB
  refine ⟨M,loss,hl,?_⟩
  intro v L _ _ _ hv chart t Y₀ ht Y N a hn ha he z hz x y hcurve pt ev hev u hu
  apply h v L hv chart t Y₀ ht Y N a hn ha he z hz x y hcurve ev _ u hu
  intro i
  rw [MvPolynomial.aeval_X]
  exact hev i

end Q484.Height.MarkedUnit
