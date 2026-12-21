import U28ActualBoundary
import Q484.Perimeter.Steiner
import Q484.Spectral.TargetGeometry

namespace Q484.Unnumbered20
open Q484.Perimeter Q484.Spectral Q484.Tensor Real
open scoped Classical
noncomputable section
variable {S : Type} [Fintype S]

private abbrev stationFin (I : Set S) : ∀ i : S, Fintype (i ∈ I → ZMod 2) :=
  fun i => inferInstanceAs (Fintype (i ∈ I → ZMod 2))

private def stationValue (Q : OrdinarySystem S) (I : Set S) :=
  Q.value (fun i => i ∈ I → ZMod 2) (fullDiagonal I (ZMod 2))

/-- The shared vertex forces the two diagonal labels to be identical. -/
private theorem stationValue_union (Q : OrdinarySystem S) (I J : Set S)
    (h : (I ∩ J).Nonempty) :
    stationValue Q (I ∪ J) ≤ stationValue Q I * stationValue Q J := by
  obtain ⟨a, ha, hb⟩ := h
  let A := fun i => i ∈ I → ZMod 2
  let B := fun i => i ∈ J → ZMod 2
  let C := fun i => i ∈ I ∪ J → ZMod 2
  let f : ∀ i, C i → A i × B i := fun _ x =>
    (fun hi => x (Or.inl hi), fun hj => x (Or.inr hj))
  let T := fun y : ∀ i, A i × B i =>
    fullDiagonal I (ZMod 2) (fun i => (y i).1) *
    fullDiagonal J (ZMod 2) (fun i => (y i).2)
  have he : fullDiagonal (I ∪ J) (ZMod 2) = fun x => T (fun i => f i (x i)) := by
    funext x
    unfold T f fullDiagonal
    by_cases hu : ∃ z : ZMod 2, ∀ i (hi : i ∈ I ∪ J), x i hi = z
    · rw [ite_eq_left hu]
      obtain ⟨z, hz⟩ := hu
      rw [ite_eq_left ⟨z, fun i hi => hz i (Or.inl hi)⟩,
        ite_eq_left ⟨z, fun i hi => hz i (Or.inr hi)⟩, one_mul]
    rw [ite_eq_right hu]
    by_cases hl : ∃ z : ZMod 2, ∀ i (hi : i ∈ I), x i (Or.inl hi) = z
    · rw [ite_eq_left hl, one_mul]
      symm
      apply ite_eq_right
      rintro ⟨w, hw⟩
      obtain ⟨z, hz⟩ := hl
      have hzw := (hz a ha).symm.trans (hw a hb)
      apply hu
      refine ⟨w, fun i hi => ?_⟩
      rcases hi with hi | hi
      · exact (hz i hi).trans hzw
      · exact hw i hi
    · rw [ite_eq_right hl, zero_mul]
  unfold stationValue
  rw [he, ← binary_value Q A B (fullDiagonal I (ZMod 2)) (fullDiagonal J (ZMod 2))]
  exact @OrdinarySystem.pullback_le S _ C (fun i => A i × B i)
    (stationFin (I ∪ J)) (fun i => inferInstanceAs (Fintype (A i × B i))) Q f T

variable {ok : ProbeImage → Prop}

private theorem stationCost_eq {Q : OrdinarySystem S} {t : ℝ} {f : ProbeImage}
    {p : S → ℝ × ℝ} (hn : ProbeNormal f.cost p Q t)
    (I : Set S) (d : ∀ i : S, Fintype (i ∈ I → ZMod 2)) :
    t * (log (stationValue Q I) / log 2) =
      @f.cost S _ p (fun i => i ∈ I → ZMod 2) d (fullDiagonal I (ZMod 2)) := by
  have hd : d = stationFin I := Subsingleton.elim _ _
  rw [hd]
  exact (@hn.value (fun i => i ∈ I → ZMod 2) (stationFin I)
    (fullDiagonal I (ZMod 2)) (fullDiagonal_ne_zero I (ZMod 2))).symm

private theorem stationJoin29 {f : ProbeImage} {p : Fin 4 → ℝ × ℝ}
    {Q : OrdinarySystem (Fin 4)} {t : ℝ} (hn : ProbeNormal f.cost p Q t)
    (I J : Set (Fin 4)) (h : (I ∩ J).Nonempty) :
    t * (log (stationValue Q (I ∪ J)) / log 2) ≤
      t * (log (stationValue Q I) / log 2) + t * (log (stationValue Q J) / log 2) := by
  have hp (K) : 0 < stationValue Q K := fullDiagonal_positive Q K (ZMod 2)
  have hl := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (log_le_log (hp _) (stationValue_union Q I J h))
      (log_pos (by norm_num : (1:ℝ) < 2)).le) hn.nonneg
  rw [log_mul (hp I).ne' (hp J).ne', add_div, mul_add] at hl
  exact hl

theorem actualFourSiteScale29 (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (p : Fin 4 → ℝ × ℝ) :
    f.cost (Fin 4) p (fun i => i ∈ (Set.univ : Set (Fin 4)) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) ≤
      f.metric (p 0) (p 1) + f.metric (p 0) (p 2) + f.metric (p 1) (p 3) := by
  have net := targetGeometry completeOrdinaryTargetsN6 (fun _ ht => ht.1)
  obtain ⟨Q,t,hn⟩ := net.normal f hf (Fin 4) p
  let pair := fun a b : Fin 4 => (↑({a,b} : Finset (Fin 4)) : Set (Fin 4))
  have edge (a b : Fin 4) (hab : a ≠ b) :
      t * (log (stationValue Q (pair a b)) / log 2) ≤ f.metric (p a) (p b) :=
    (stationCost_eq hn (pair a b) (fun i => inferInstanceAs
      (Fintype (i ∈ ({a,b} : Finset (Fin 4)) → ZMod 2)))).le.trans (net.wire f hf p a b hab).le
  have top : (Set.univ : Set (Fin 4)) = (pair 0 1 ∪ pair 0 2) ∪ pair 1 3 := by
    ext i
    fin_cases i <;> simp [pair] <;> decide
  refine (stationCost_eq hn Set.univ (fun i => inferInstanceAs
    (Fintype (i ∈ (Set.univ : Set (Fin 4)) → ZMod 2)))).symm.le.trans ?_
  rw [top]
  refine (stationJoin29 hn (pair 0 1 ∪ pair 0 2) (pair 1 3) ⟨1, Or.inl (by simp [pair]), by simp [pair]⟩).trans ?_
  refine add_le_add ?_ (edge 1 3 (by decide))
  exact (stationJoin29 hn (pair 0 1) (pair 0 2) ⟨0, by simp [pair], by simp [pair]⟩).trans
    (add_le_add (edge 0 1 (by decide)) (edge 0 2 (by decide)))

#print axioms actualFourSiteScale29
end
end Q484.Unnumbered20
