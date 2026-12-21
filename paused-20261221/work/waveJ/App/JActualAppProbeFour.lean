import JActualAppProbeTransport
import JActualAppNodeSelector
import Q484.Tensor.ProbeSelectorRange
import Q484.Spectral.SubsetDiagonal
import Q484.Spectral.StationEmbedding
import U28ActualBoundary
import Q484.Perimeter.Steiner
import Q484.Spectral.TargetGeometry

namespace Q484.Unnumbered20.ProbeFour29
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

private theorem stationJoin29 {f : ProbeImage} {p : S → ℝ × ℝ}
    {Q : OrdinarySystem (S)} {t : ℝ} (hn : ProbeNormal f.cost p Q t)
    (I J : Set (S)) (h : (I ∩ J).Nonempty) :
    t * (log (stationValue Q (I ∪ J)) / log 2) ≤
      t * (log (stationValue Q I) / log 2) + t * (log (stationValue Q J) / log 2) := by
  have hp (K) : 0 < stationValue Q K := fullDiagonal_positive Q K (ZMod 2)
  have hl := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (log_le_log (hp _) (stationValue_union Q I J h))
      (log_pos (by norm_num : (1:ℝ) < 2)).le) hn.nonneg
  rw [log_mul (hp I).ne' (hp J).ne', add_div, mul_add] at hl
  exact hl

set_option maxHeartbeats 2500000
theorem stationWireCost29 {f : ProbeImage} (hf : targetImages completeOrdinaryTargetsN6 f)
    {p : S → ℝ × ℝ} {Q : OrdinarySystem S} {t : ℝ} (hn : ProbeNormal f.cost p Q t)
    (I : Set S) [Fintype ↥I] (a b : S) (ha : a ∈ I) (hb : b ∈ I)
    (hab : a ≠ b) (cover : ∀ i ∈ I, i = a ∨ i = b) :
    t * (log (stationValue Q I) / log 2) = f.metric (p a) (p b) := by
  let u : Fin 2 → ↥I := fun i => if i = 0 then ⟨a,ha⟩ else ⟨b,hb⟩
  have h0 : (u 0).val = a := rfl
  have h1 : (u 1).val = b := rfl
  have bij : Function.Bijective u := by
    constructor
    · intro i j h
      have e := congrArg Subtype.val h
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact (hab e).elim | exact (hab e.symm).elim
    · intro i
      rcases cover i.val i.property with h|h
      · exact ⟨0,Subtype.ext (h0.trans h.symm)⟩
      · exact ⟨1,Subtype.ext (h1.trans h.symm)⟩
  let e := Equiv.ofBijective u bij
  letI : Nontrivial ↥I := ⟨⟨⟨a,ha⟩,⟨b,hb⟩,fun h => hab (congrArg Subtype.val h)⟩⟩
  have net := targetGeometry completeOrdinaryTargetsN6 (fun _ ht => ht.1)
  obtain ⟨R,c,hr⟩ := net.normal f hf ↥I (fun i => p i.val)
  let y : Fin 2 → ℝ × ℝ := fun i => p (e i).val
  have aux (J : Set (Fin 2)) (hj : J = Set.univ)
      (F : ∀ i : Fin 2, Fintype (i ∈ J → ZMod 2)) :
      @f.cost (Fin 2) _ y (fun i => i ∈ J → ZMod 2) F (fullDiagonal J (ZMod 2)) =
        f.cost (Fin 2) y (fun i => i ∈ (Set.univ : Set (Fin 2)) → ZMod 2)
          (fullDiagonal Set.univ (ZMod 2)) := by
    subst J
    exact congrArg (fun G => @f.cost (Fin 2) _ y (fun i => i ∈ (Set.univ : Set (Fin 2)) → ZMod 2)
      G (fullDiagonal Set.univ (ZMod 2))) (Subsingleton.elim F _)
  unfold stationValue
  rw [subsetDiagonal, ← hn.placed _ _ _ (fullDiagonal_ne_zero _ _),
    probeSelectorEquiv e _ hr]
  exact (aux (↑({0,1} : Finset (Fin 2))) (by ext i; fin_cases i <;> simp)
    (fun i => inferInstanceAs (Fintype (i ∈ ({0,1} : Finset (Fin 2)) → ZMod 2)))).symm.trans
      (net.wire f hf y 0 1 (by decide))

theorem actualProbeFour29 {f : ProbeImage} (hf : targetImages completeOrdinaryTargetsN6 f)
    {p : Bool × Bool → ℝ × ℝ} {Q : OrdinarySystem (Bool × Bool)} {t : ℝ}
    (hn : ProbeNormal f.cost p Q t)
    (a b c d : Bool × Bool) (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d)
    (cover : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d) :
    t ≤ cartesianLength (p a) (p b) + cartesianLength (p b) (p c) +
      cartesianLength (p c) (p d) := by
  let Δ := fun I => t * (log (stationValue Q I) / log 2)
  let pair := fun u v : Bool × Bool =>
    (↑({u,v} : Finset (Bool × Bool)) : Set (Bool × Bool))
  have edge (u v : Bool × Bool) (huv : u ≠ v) :
      Δ (pair u v) ≤ cartesianLength (p u) (p v) :=
    (stationWireCost29 hf hn (pair u v) u v (by simp [pair]) (by simp [pair]) huv
      (by intro i hi; simpa [pair] using hi)).le.trans (f.short _ _)
  have h₁ : Δ (pair a b ∪ pair b c) ≤ Δ (pair a b) + Δ (pair b c) :=
    stationJoin29 hn _ _ ⟨b, by simp [pair], by simp [pair]⟩
  have h₂ : Δ ((pair a b ∪ pair b c) ∪ pair c d) ≤
      Δ (pair a b ∪ pair b c) + Δ (pair c d) :=
    stationJoin29 hn _ _ ⟨c, Or.inr (by simp [pair]), by simp [pair]⟩
  have hall : (pair a b ∪ pair b c) ∪ pair c d = Set.univ := by
    apply Set.eq_univ_of_forall
    intro i
    rcases cover i with h|h|h|h <;> subst i <;> simp [pair]
  have ht : Δ Set.univ = t := (stationCost_eq hn Set.univ (fun i => inferInstanceAs
    (Fintype (i ∈ (Set.univ : Set (Bool × Bool)) → ZMod 2)))).trans (hn.selector rfl).symm
  rw [hall, ht] at h₂
  exact h₂.trans (add_le_add (h₁.trans (add_le_add (edge a b hab) (edge b c hbc)))
    (edge c d hcd))

theorem actualProbeStepFour29 {s : ℕ} (U : ℝ) (j : Fin s)
    {f : ProbeImage} (hf : targetImages completeOrdinaryTargetsN6 f)
    (a b c d : Bool × Bool) (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d)
    (cover : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d) :
    let p := fun i => extendedPosition s U (stepSite j i)
    f.cost (Bool × Bool) p
      (fun i => i ∈ (Set.univ : Set (Bool × Bool)) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) ≤
      cartesianLength (p a) (p b) + cartesianLength (p b) (p c) +
        cartesianLength (p c) (p d) := by
  intro p
  have net := targetGeometry completeOrdinaryTargetsN6 (fun _ ht => ht.1)
  obtain ⟨Q,t,hn⟩ := net.normal f hf (Bool × Bool) p
  exact (hn.selector rfl).symm.le.trans (actualProbeFour29 hf hn a b c d hab hbc hcd cover)

#print axioms actualProbeStepFour29
end
end Q484.Unnumbered20.ProbeFour29
