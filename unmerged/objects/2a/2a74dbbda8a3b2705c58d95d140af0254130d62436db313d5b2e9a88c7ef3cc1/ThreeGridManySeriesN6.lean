import Q484.MixedSlots.ThreeGridManyRateN6
import Q484.FourierCut.Polynomial
namespace Q484.ChartPhysical
open Q484.Crystal Q484.FourierCut Filter Topology MvPolynomial
open scoped PeriodPair
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true
variable {ι Vars K F : Type} {d : ℕ} [Field K] [Field F] [Algebra K F] [Algebra K ℂ]

def threeGridManySpecializeN6 (F : Type) [Field F] [Algebra K F] (x : Vars → ℤ)
    (q : MvPolynomial (Vars ⊕ (ι × Fin 3)) K) : MvPolynomial (ι × Fin 3) F :=
  eval₂Hom (C.comp (algebraMap K F)) (Sum.elim (fun a => C (x a : F)) X) q

theorem threeGridManySpecialize_evalN6 (φ : F →ₐ[K] ℂ) (x : Vars → ℤ)
    (q : MvPolynomial (Vars ⊕ (ι × Fin 3)) K) (a : ι × Fin 3 → ℂ) :
    eval a (MvPolynomial.map φ.toRingHom (threeGridManySpecializeN6 F x q)) =
      eval (Sum.elim (fun i => (x i : ℂ)) a) (MvPolynomial.map (algebraMap K ℂ) q) := by
  unfold threeGridManySpecializeN6
  induction q using MvPolynomial.induction_on with
  | C c => simp only [eval₂Hom_C,RingHom.comp_apply,map_C,eval_C,AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom,φ.commutes]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,hp,eval₂Hom_X',map_X,eval_X]
    cases i <;> simp

theorem threeGridManySeriesN6 [Fintype Vars] [Fintype ι]
    (pp : ι → PeriodPair) (z w : ι → (Fin d → ℂ) →ₗ[ℂ] ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ) (c : Fin d → ℂ)
    (hc : ∀ i, z i c ∉ (pp i).lattice)
    (r s : ι → Fin d → MvPolynomial Vars K) (g : ι → K)
    (x : Vars → ℤ) (φ : F →ₐ[K] ℂ) (q : MvPolynomial (Vars ⊕ (ι × Fin 3)) K)
    (hr : ∀ i l, z i (symbolDirections M l) = eval₂Hom (algebraMap K ℂ) (fun a => (x a : ℂ)) (r i l))
    (hs : ∀ i l, w i (symbolDirections M l) = eval₂Hom (algebraMap K ℂ) (fun a => (x a : ℂ)) (s i l))
    (hg : ∀ i, algebraMap K ℂ (g i) = (pp i).g₂ / 2)
    (b : ι × Fin 3 → ℂ) (hb : b = threeGridManyVectorN6 pp z w c) :
    let gen := threeGridManyVectorN6 pp z w
    let p := threeGridManySpecializeN6 F x q
    let P := threeGridTaylor (threeGridManyFieldN6 r s g) q
    AnalyticAt ℂ (conjugatePolynomial φ.toRingHom p gen) c ∧ ∀ᶠ u in 𝓝 (0 : Fin d → ℂ),
      HasSum (fun k => eval₂Hom (eval₂Hom (algebraMap K ℂ) b)
        (fun a => (x a : ℂ)) (P k) * ∏ i, u i ^ k i)
        (conjugatePolynomial φ.toRingHom p gen (c + ∑ i, u i • symbolDirections M i)) := by
  intro gen p P
  have he : conjugatePolynomial φ.toRingHom p gen =
      fun y => eval (Sum.elim (fun i => (x i : ℂ)) (gen y)) (MvPolynomial.map (algebraMap K ℂ) q) :=
    funext fun y => threeGridManySpecialize_evalN6 φ x q (gen y)
  rw [he,hb]
  exact threeGridExpansion (threeGridManyFieldN6 r s g) q (fun a => (x a : ℂ))
    (symbolDirections M) c gen (threeGridManyVectorN6Analytic pp z w c hc)
    (threeGridManyRateN6 pp z w M c hc r s g _ hr hs hg)
#print axioms threeGridManySeriesN6
end
end Q484.ChartPhysical
