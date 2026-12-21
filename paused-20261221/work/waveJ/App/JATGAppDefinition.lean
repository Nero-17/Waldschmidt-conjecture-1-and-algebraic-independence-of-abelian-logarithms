import JAmbientAppField

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical
noncomputable section

/-- ATG §3.2. The data used on an injectively placed finite family.
The insertion identity is needed only for a binary diagonal. -/
theorem atgPlaneField1500 {𝕜 X : Type} [Field 𝕜] [CharZero 𝕜] [MetricSpace X]
    (f : ℝ × ℝ → X) (iso : ∀ a b, dist (f a) (f b) = cartesianLength a b)
    (price : Set X → ℝ)
    (cost : ∀ (S : Type) [Fintype S] (p : S → X) (D : S → Type)
      [∀ i, Fintype (D i)], ((∀ i, D i) → 𝕜) → ℝ)
    (full : ∀ (S : Type) [Fintype S] [Nonempty S] (p : S → X), Function.Injective p →
      cost S p (fun i => i ∈ (Set.univ : Set S) → Fin 2)
        (Scalar.fullDiagonal Set.univ (Fin 2)) = price (Set.range p))
    (insertTrivial : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      ∀ I : Set S, I.Nonempty → cost S p (fun i => i ∈ I → Fin 2)
        (Scalar.fullDiagonal I (Fin 2)) =
        cost I (fun i : I => p i.val) (fun i => i ∈ (Set.univ : Set I) → Fin 2)
          (Scalar.fullDiagonal Set.univ (Fin 2)))
    (wire : ∀ a b : X, a ≠ b →
      cost (Fin 2) ![a,b] (fun i => i ∈ (Set.univ : Set (Fin 2)) → Fin 2)
        (Scalar.fullDiagonal Set.univ (Fin 2)) = dist a b)
    (collapse : ∀ (S : Type) [Fintype S] [Subsingleton S] (p : S → X)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 → cost S p D V = 0)
    (systems : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      (∃ i j, 0 < dist (p i) (p j)) →
      0 < price (Set.range p) ∧ ∃ Q : Scalar.OrdinarySystem 𝕜 S,
        ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 →
          cost S p D V = price (Set.range p) * (Real.log (Q.value D V) / Real.log 2)) :
    (∀ V : Set (ℝ × ℝ), V.Finite → V.Nonempty → price (f '' V) = δ V) ∧
    (∀ (S : Type) [Fintype S] [DecidableEq S]
      (p : S → ℝ × ℝ), Function.Injective p →
      ∀ (I : Set S), I.Nonempty → ∀ (D : Type) [Fintype D] [Nonempty D],
        cost S (f ∘ p) (fun i => i ∈ I → D) (Scalar.fullDiagonal I D) =
          δ (p '' I) * (Real.log (Fintype.card D) / Real.log 2)) := by
  have nz (S : Type) [Fintype S] :
      Scalar.fullDiagonal (𝕜 := 𝕜) (Set.univ : Set S) (Fin 2) ≠ 0 := by
    intro he
    have h := congrFun he (fun _ _ => 0)
    rw [Scalar.fullDiagonal, ite_eq_left ⟨0,fun _ _ => rfl⟩] at h
    exact one_ne_zero h
  have metric : ∀ a b, price {a,b} = dist a b := by
    intro a b
    by_cases hab : a = b
    · subst b
      have hp : Function.Injective (fun _ : Unit => a) := fun _ _ _ => Subsingleton.elim _ _
      have he := (full Unit (fun _ => a) hp).symm.trans
        (collapse Unit (fun _ => a) _ _ (nz Unit))
      simpa using he
    · have hp : Function.Injective (![a,b] : Fin 2 → X) := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | exact (hab hij).elim | exact (hab hij.symm).elim
      have hr : Set.range (![a,b] : Fin 2 → X) = {a,b} := by
        ext y
        constructor
        · rintro ⟨i,rfl⟩
          fin_cases i <;> simp
        · intro hy
          rcases Set.mem_insert_iff.mp hy with h | h
          · exact ⟨0,h.symm⟩
          · exact ⟨1,(Set.mem_singleton_iff.mp h).symm⟩
      have he := (full (Fin 2) ![a,b] hp).symm.trans (wire a b hab)
      rwa [hr] at he
  refine ordinaryFieldPlane1454 dist dist_self f iso price metric cost ?_ collapse ?_
  · intro S inst p hp I hi
    letI : Nonempty I := hi.to_subtype
    have hr : Set.range (fun i : I => p i.val) = p '' I := by
      ext y
      exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.property,h⟩, fun ⟨i,hi',h⟩ => ⟨⟨i,hi'⟩,h⟩⟩
    exact (insertTrivial S p hp I hi).trans
      ((full I (fun i : I => p i.val) (hp.comp Subtype.val_injective)).trans (congrArg price hr))
  · intro S inst nt p hp
    obtain ⟨i,j,hij⟩ := exists_pair_ne S
    obtain ⟨ht,Q,hQ⟩ := systems S p hp ⟨i,j,dist_pos.mpr (hp.ne hij)⟩
    refine ⟨Q, price (Set.range p), ht.le, ?_, hQ⟩
    have he := (hQ _ _ (nz S)).symm.trans (full S p hp)
    have he' := mul_left_cancel₀ ht.ne' (he.trans (mul_one _).symm)
    have hlog := (div_eq_iff (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2)))).mp he'
    rw [one_mul] at hlog
    have hv := congrArg Real.exp hlog
    rw [Real.exp_log (scalarValuePositive1454 Q _ _ (nz S)),
      Real.exp_log (by norm_num : (0:ℝ) < 2)] at hv
    exact hv

end
end Q484.Perimeter
