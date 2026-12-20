import Q484.Crystal.ExceptionNeroGateSeparate
import Q484.Crystal.ExceptionNeroGateChosen

namespace Q484.Crystal
open scoped Classical
variable {L I H Ω : Type} [Field L] [Algebra L ℂ] [Fintype I] [DecidableEq I] [Fintype Ω]
set_option maxHeartbeats 1800000

theorem exceptionNeroGateGlobal (w : ℂ) (hw : w^2 = -3)
    (ℓ : Ω → I → (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (c : Ω → ℂ)
    (d : I → ℕ) (t k : Ω → I → ℕ)
    (ht : ∀ ω i, t ω i ≤ d i) (et : ∀ ω i, Even (t ω i)) (hk : ∀ ω i, k ω i ≤ t ω i)
    (p q : Fin 4 → L × L)
    (hp : neroModeCast p = neroConcreteNormalize (neroConcreteP w))
    (hq : neroModeCast q = neroConcreteNormalize (neroConcreteQ w))
    (F₀ : (I → NeroSL L) → L)
    (hc : ∀ x, neroPolarFunction t k ℓ c (fun i => neroGateCast (x i)) = algebraMap L ℂ (F₀ x))
    (Q : MvPolynomial (I × Fin 2 × Fin 2) ℂ)
    (hf : ∀ x, neroPolarFunction t k ℓ c x = MvPolynomial.eval (neroCoordinates x) Q)
    : ∃ (J : Type) (_ : Fintype J) (word : J → Fin (∑ i, 4*d i) → I × Fin 4)
        (Φ : J → (Fin (∑ i, 4*d i) → Fin 2) → L),
      (∀ j i, Fintype.card {s // (word j s).1 = i} = 4*d i) ∧
      (∀ j u, Φ j u ≠ 0 → ∀ i, (∑ s, if (word j s).1 = i then
        (if u s = 0 then (1 : ℤ) else -1) else 0) = 0) ∧
      (∀ j a, (fun g : I → NeroSL L => neroGateFlatRead (word j) (Φ j)
          (fun l => neroModeMatrix p q l.2 * (g l.1).val) a) ∈ neroGateSpan (fun i => 3*d i) F₀) ∧
      ∀ P ∈ neroEvenProducts L (fun i => 3*d i),
        F₀ * P ∈ Submodule.span L
          (Set.range fun z : J × (Fin (∑ i, 4*d i) → Fin 2) =>
            fun g : I → NeroSL L => neroGateFlatRead (word z.1) (Φ z.1)
              (fun l => neroModeMatrix p q l.2 * (g l.1).val) z.2) := by
  obtain ⟨D,fd,G,sep,inc⟩ := exceptionNeroGateSeparate w hw ℓ c d t k ht et hk p q hp hq F₀ hc Q hf
  obtain ⟨J,fj,word,Φ,_,count,bal,safe,cover⟩ :=
    exceptionNeroGateChosen w hw ℓ c d t k ht et hk p q hp hq G F₀ hc Q hf
  let A := neroGateAmbient L I (∑ i, 4*d i)
  let M := fun i => 3*d i
  let col := fun z : J × (Fin (∑ i, 4*d i) → Fin 2) =>
    fun g : I → NeroSL L => neroGateFlatRead (word z.1) (Φ z.1)
      (fun l => neroModeMatrix p q l.2 * (g l.1).val) z.2
  have mem (z) : col z ∈ A :=
    exceptionNeroGateAmbient _ _ _ _
  refine ⟨J,fj,word,Φ,count,bal,?_,?_⟩
  · intro j a
    exact exceptionNeroGateReflect A _ G sep inc _ (mem (j,a)) (safe j a)
  intro P hP
  let S := Submodule.span L (Set.range col)
  have sub : S ≤ A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact mem z
  apply exceptionNeroGateReflect A S G sep sub _ (inc (exceptionNeroGateStart M F₀ P hP))
  refine Submodule.span_mono ?_ (cover P hP)
  rintro _ ⟨z,rfl⟩
  exact ⟨⟨col z,Submodule.subset_span ⟨z,rfl⟩⟩,rfl⟩
#print axioms exceptionNeroGateGlobal
end Q484.Crystal
