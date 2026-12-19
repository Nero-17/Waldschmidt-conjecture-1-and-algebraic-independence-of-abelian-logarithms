import Q484.CrystalFull.JetModelFive
namespace Q484.JointCrystal.ManyNodeVectorModel
open Q484.CrystalFull
theorem manyPairRawIntegral {S L F K : Type} [Field L] [Field F] [NormedField K]
    [IsUltrametricDist K] [Algebra L F] [Algebra L K] (σ : F →ₐ[L] K) (R : Subring K)
    (mem : ∀ a : K, a ∈ R ↔ ‖a‖ ≤ 1)
    (c d₀ : Option S → Fin 5 → R) (C D₀ : Option S → Fin 5 → L)
    (eqC : ∀ s, (σ.toRingHom.comp (algebraMap L F)) ∘ C s = R.subtype ∘ c s)
    (eqD : ∀ s, (σ.toRingHom.comp (algebraMap L F)) ∘ D₀ s = R.subtype ∘ d₀ s)
    (u : L) (hu : ‖(σ.toRingHom.comp (algebraMap L F)) u‖ < 1) :
    ∀ s, let E := ((jetModelFive (C s) (D₀ s)).map (Polynomial.evalRingHom u)).baseChange K
      ‖E.a₁‖ ≤ 1 ∧ ‖E.a₂‖ ≤ 1 ∧ ‖E.a₃‖ ≤ 1 ∧ ‖E.a₄‖ ≤ 1 ∧ ‖E.a₆‖ ≤ 1 := by
  intro s E
  have h (j : Fin 5) : ‖algebraMap L K (C s j + u * D₀ s j)‖ ≤ 1 := by
    rw [← σ.commutes]
    change ‖(σ.toRingHom.comp (algebraMap L F)) _‖ ≤ 1
    rw [map_add,map_mul,show (σ.toRingHom.comp (algebraMap L F)) (C s j) = R.subtype (c s j) from
      congrFun (eqC s) j,show (σ.toRingHom.comp (algebraMap L F)) (D₀ s j) = R.subtype (d₀ s j) from
      congrFun (eqD s) j]
    exact (mem _).mp (R.add_mem (c s j).property (R.mul_mem ((mem _).mpr hu.le) (d₀ s j).property))
  simpa only [E,WeierstrassCurve.baseChange,WeierstrassCurve.map,jetModelFive,
    Polynomial.coe_evalRingHom,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
    using And.intro (h 0) (And.intro (h 1) (And.intro (h 2) (And.intro (h 3) (h 4))))

#print axioms manyPairRawIntegral
end Q484.JointCrystal.ManyNodeVectorModel
