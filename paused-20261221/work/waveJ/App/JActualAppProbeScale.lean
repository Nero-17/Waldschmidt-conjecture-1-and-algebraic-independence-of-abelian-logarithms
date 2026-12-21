import JActualAppNodeSelector
import Q484.Tensor.ProbeSelectorRange
import Q484.Spectral.SubsetDiagonal
import Q484.Spectral.StationEmbedding
import U28ActualBoundary
import Q484.Perimeter.Steiner
import Q484.Spectral.TargetGeometry

namespace Q484.Unnumbered20.ProbeScale29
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

theorem stationBinaryScale29 {f : ProbeImage} (hf : targetImages completeOrdinaryTargetsN6 f)
    {p : Bool → ℝ × ℝ} {Q : OrdinarySystem Bool} {t : ℝ} (hn : ProbeNormal f.cost p Q t) :
    t = f.metric (p false) (p true) := by
  have h := stationWireCost29 hf hn Set.univ false true (Set.mem_univ _) (Set.mem_univ _)
    (by decide) (by intro i _; cases i <;> simp)
  exact (hn.selector rfl).trans
    ((stationCost_eq hn Set.univ (fun i => inferInstanceAs
      (Fintype (i ∈ (Set.univ : Set Bool) → ZMod 2)))).symm.trans h)

theorem actualProbeScale29 {s : ℕ} {U : ℝ} (hs : 0 < s) (hu : 40 ≤ U)
    (hsu : (s : ℝ) ≤ U) (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f) :
    f.cost (ChainSites s) (chainPosition s U)
      (fun i => i ∈ (Set.univ : Set (ChainSites s)) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) ≤ 2 := by
  let y := extendedPosition s U
  let x := stationAbscissa s U
  let o : ExtendedSites s := .inl (.inl 0)
  let e : ExtendedSites s := .inl (.inl 1)
  let foot : Fin s → ExtendedSites s := Sum.inr
  let tip : Fin s → ExtendedSites s := fun i => .inl (.inr i)
  have net := targetGeometry completeOrdinaryTargetsN6 (fun _ ht => ht.1)
  obtain ⟨Q,t,hn⟩ := net.normal f hf (ExtendedSites s) y
  refine (actualNodeSelector29 f y Q t hn).trans ?_
  let Δ := fun I => t * (log (stationValue Q I) / log 2)
  let pair := fun a b : ExtendedSites s => (↑({a,b} : Finset (ExtendedSites s)) : Set (ExtendedSites s))
  have edge (a b : ExtendedSites s) (hab : a ≠ b) :
      Δ (pair a b) ≤ cartesianLength (y a) (y b) :=
    (stationWireCost29 hf hn (pair a b) a b (by simp [pair]) (by simp [pair]) hab
      (by intro i hi; simpa [pair] using hi)).le.trans (f.short _ _)
  have hp : 0 < U := by linarith
  obtain ⟨h0,hend,hx,_,hmono⟩ := stationAbscissa_bounds hs (by linarith : 8 ≤ U) hsu
  have path (n : ℕ) (hn' : n ≤ s) :
      ∃ (I : Set (ExtendedSites s)) (v : ExtendedSites s),
        o ∈ I ∧ e ∈ I ∧ v ∈ I ∧ y v = (x n,0) ∧
        (∀ i : Fin s, i.val < n → foot i ∈ I ∧ tip i ∈ I) ∧
        Δ I ≤ 1 + x n + (n:ℝ)*(U^20)⁻¹ := by
    induction n with
    | zero =>
      refine ⟨pair o e,o,by simp [pair],by simp [pair],by simp [pair],?_,?_,?_⟩
      · simp [o,y,extendedPosition,chainPosition,x,h0]
      · intro i hi; omega
      · refine (edge o e (by simp [o,e])).trans ?_
        norm_num [o,e,y,extendedPosition,chainPosition,x,h0,cartesianLength]
    | succ n ih =>
      obtain ⟨I,v,ho,he,hv,hy,hmem,hd⟩ := ih (by omega)
      let j : Fin s := ⟨n,hn'⟩
      have yj : y (foot j) = (x (n+1),0) := rfl
      have hdiff : v ≠ foot j := by
        intro heq
        have he' := congrArg Prod.fst (hy.symm.trans ((congrArg y heq).trans yj))
        have gap := (stationAbscissa_bounds hs (by linarith : 8 ≤ U) hsu).2.2.2.1 n hn'
        change stationAbscissa s U n = stationAbscissa s U (n+1) at he'
        rw [he', sub_self] at gap
        exact (not_le_of_gt (by positivity : 0 < (U^4)⁻¹)) gap
      have horizontal := edge v (foot j) hdiff
      rw [hy,yj] at horizontal
      have hor : Δ (pair v (foot j)) ≤ x (n+1) - x n := by
        simpa [cartesianLength, Real.sqrt_sq_eq_abs, abs_of_nonpos
          (sub_nonpos.mpr (show x n ≤ x (n+1) from hmono n hn')), neg_sub] using horizontal
      have vert : Δ (pair (foot j) (tip j)) ≤ (U^20)⁻¹ := by
        refine (edge _ _ (by simp [foot,tip])).trans ?_
        change cartesianLength (x (n+1),0) (x (n+1),2*(U^20)⁻¹*x (n+1)) ≤ _
        have hxi : 0 ≤ x (n+1) := (hx n hn').1
        have hhalf : x (n+1) ≤ 1/2 := (hx n hn').2.2
        simp only [cartesianLength, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add,
          zero_sub, Real.sqrt_sq_eq_abs, abs_neg, abs_of_nonneg (by positivity :
          0 ≤ 2*(U^20)⁻¹*x (n+1))]
        linarith only [mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ (U^20)⁻¹)]
      let J := I ∪ pair v (foot j)
      have hJ : Δ J ≤ Δ I + Δ (pair v (foot j)) :=
        stationJoin29 hn _ _ ⟨v,hv,by simp [pair]⟩
      have hj : foot j ∈ J := Or.inr (by simp [pair])
      refine ⟨J ∪ pair (foot j) (tip j),foot j,Or.inl (Or.inl ho),Or.inl (Or.inl he),
        Or.inl hj,yj,?_,?_⟩
      · intro i hi
        by_cases h : i.val = n
        · have hij : i = j := Fin.ext h
          subst i
          exact ⟨Or.inl hj,Or.inr (by simp [pair])⟩
        obtain ⟨a,b⟩ := hmem i (by omega)
        exact ⟨Or.inl (Or.inl a),Or.inl (Or.inl b)⟩
      · refine (stationJoin29 hn J (pair (foot j) (tip j))
          ⟨foot j,hj,by simp [pair]⟩).trans ?_
        change Δ J + Δ (pair (foot j) (tip j)) ≤ _
        rw [Nat.cast_succ]
        linarith only [hJ,hd,hor,vert]
  obtain ⟨I,v,ho,he,_,_,hmem,hd⟩ := path s le_rfl
  have hall : I = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ((i|i)|i)
    · fin_cases i
      · exact ho
      · exact he
    · exact (hmem i i.isLt).2
    · exact (hmem i i.isLt).1
  rw [hall] at hd
  have ht : Δ Set.univ = t := (stationCost_eq hn Set.univ (fun i => inferInstanceAs
    (Fintype (i ∈ (Set.univ : Set (ExtendedSites s)) → ZMod 2)))).trans (hn.selector rfl).symm
  have hsmall : (s:ℝ)*(U^20)⁻¹ ≤ 1/2 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    have hpow := pow_le_pow_right₀ (by linarith : 1 ≤ U) (by decide : 2 ≤ 20)
    nlinarith
  have hxend : x s = 1/2 := hend
  linarith only [ht,hd,hsmall,hxend]
#print axioms actualProbeScale29
end
end Q484.Unnumbered20.ProbeScale29


