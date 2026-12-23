import Q484Recovery059
import Q484Recovery068
import Q484Recovery071
import Q484Recovery081
import Q484.Perimeter.TreeSites
import Q484.Spectral.TargetGeometry
import Q484.Tensor.EntryRelabel
import Q484.Spectral.LaurentNodes
import Q484.Spectral.TransferOutput
import Q484.Spectral.GaussianLaurent

namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Real Polynomial
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
noncomputable section

/- Adapt Perimeter.Tree and TreeSites to the two fields of ImageGeometry
   needed here. This avoids assuming terminal flux or a bound on a. -/
variable {S : Type} [Fintype S]

private abbrev treeFin (I : Set S) : ∀ i : S, Fintype (i ∈ I → ZMod 2) :=
  fun i => inferInstanceAs (Fintype (i ∈ I → ZMod 2))

private def treeValue (Q : OrdinarySystem S) (I : Set S) :=
  Q.value (fun i => i ∈ I → ZMod 2) (fullDiagonal I (ZMod 2))

private theorem treeValue_single (Q : OrdinarySystem S) (a : S) :
    treeValue Q {a} ≤ 1 := by
  have he : fullDiagonal ({a} : Set S) (ZMod 2) = fun _ => (1 : ℂ) := by
    funext x
    refine ite_eq_left ⟨x a (by simp), ?_⟩
    intro i hi
    obtain rfl := Set.mem_singleton_iff.mp hi
    rfl
  unfold treeValue
  rw [he]
  have h := Q.pullback_le (D := fun i => i ∈ ({a} : Set S) → ZMod 2)
    (E := fun _ => Unit) (fun _ _ => ()) (fun _ => (1 : ℂ))
  rw [Q.unit 1 one_ne_zero] at h
  exact h

/-- The shared vertex forces the two diagonal labels to be identical. -/
private theorem treeValue_union (Q : OrdinarySystem S) (I J : Set S)
    (h : (I ∩ J).Nonempty) :
    treeValue Q (I ∪ J) ≤ treeValue Q I * treeValue Q J := by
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
  unfold treeValue
  rw [he, ← binary_value Q A B (fullDiagonal I (ZMod 2)) (fullDiagonal J (ZMod 2))]
  exact @OrdinarySystem.pullback_le S _ C (fun i => A i × B i)
    (treeFin (I ∪ J)) (fun i => inferInstanceAs (Fintype (A i × B i))) Q f T

variable {ok : ProbeImage → Prop}

private theorem treeCost_eq {Q : OrdinarySystem S} {t : ℝ} {f : ProbeImage}
    {p : S → ℝ × ℝ} (hn : ProbeNormal f.cost p Q t)
    (I : Set S) (d : ∀ i : S, Fintype (i ∈ I → ZMod 2)) :
    t * (log (treeValue Q I) / log 2) =
      @f.cost S _ p (fun i => i ∈ I → ZMod 2) d (fullDiagonal I (ZMod 2)) := by
  have hd : d = treeFin I := Subsingleton.elim _ _
  rw [hd]
  exact (@hn.value (fun i => i ∈ I → ZMod 2) (treeFin I)
    (fullDiagonal I (ZMod 2)) (fullDiagonal_ne_zero I (ZMod 2))).symm

private theorem tree_bound {r : ℕ} (net : ImageGeometry ok) (f : ProbeImage)
    (hf : ok f) (p : Fin r → ℝ × ℝ) {Q : OrdinarySystem (Fin r)} {t : ℝ}
    (hn : ProbeNormal f.cost p Q t) {V : Set (Fin r)} {L : ℝ} (h : TreeSpan p V L) :
    t * (log (treeValue Q V) / log 2) ≤ L := by
  have hp (I) : 0 < treeValue Q I := fullDiagonal_positive Q I (ZMod 2)
  have hlog : 0 < log 2 := log_pos (by norm_num)
  induction h with
  | root i =>
    exact mul_nonpos_of_nonneg_of_nonpos hn.nonneg
      (div_nonpos_of_nonpos_of_nonneg (log_nonpos (hp _).le (treeValue_single Q i)) hlog.le)
  | @step V L a b _ ha hb ih =>
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    let J : Set (Fin r) := (↑({a,b} : Finset (Fin r)) : Set (Fin r))
    have hU : insert b V = V ∪ J := by
      ext i
      simp only [J, Set.mem_insert_iff, Set.mem_union, Finset.mem_coe,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases he : i = a
      · subst i
        simp [ha]
      · simp [he, or_comm]
    have hv := treeValue_union Q V J ⟨a,ha,by simp [J]⟩
    have hw : t * (log (treeValue Q J) / log 2) ≤ cartesianLength (p a) (p b) := by
      exact (treeCost_eq hn J (fun i => inferInstanceAs
        (Fintype (i ∈ ({a,b} : Finset (Fin r)) → ZMod 2)))).le.trans
        ((net.wire f hf p a b hab).le.trans (f.short _ _))
    rw [hU]
    have hl := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (log_le_log (hp _) hv) hlog.le) hn.nonneg
    rw [log_mul (hp V).ne' (hp J).ne', add_div, mul_add] at hl
    exact hl.trans (add_le_add ih hw)

private theorem imageTree29 {r : ℕ} [Nontrivial (Fin r)] (net : ImageGeometry ok)
    (f : ProbeImage) (hf : ok f) (p : Fin r → ℝ × ℝ) {L : ℝ}
    (h : TreeSpan p Set.univ L) :
    f.cost (Fin r) p (fun i => i ∈ (Set.univ : Set (Fin r)) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) ≤ L := by
  obtain ⟨Q,t,hn⟩ := net.normal f hf (Fin r) p
  exact (treeCost_eq hn Set.univ (fun i => inferInstanceAs
    (Fintype (i ∈ (Set.univ : Set (Fin r)) → ZMod 2)))).symm.le.trans
    (tree_bound net f hf p hn h)

private theorem imageTree29_sites {ok : ProbeImage → Prop} [Nontrivial S]
    (net : ImageGeometry ok) (f : ProbeImage) (hf : ok f)
    (p : S → ℝ × ℝ) {L : ℝ} (h : TreeSpan p Set.univ L) :
    f.cost S p (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) ≤ L := by
  let e := Fintype.equivFin S
  letI : Nontrivial (Fin (Fintype.card S)) := e.injective.nontrivial
  let x := fun j => p (e.symm j)
  have hs : TreeSpan x Set.univ L := by
    have ht := h.transport e
    rw [Set.image_univ, e.surjective.range_eq] at ht
    exact ht
  obtain ⟨Q,t,hn⟩ := net.normal f hf _ x
  have he := probeSelectorEquiv e x hn
  rw [show (fun i => x (e i)) = p from funext fun i => congrArg p (e.symm_apply_apply i)] at he
  exact he.symm.le.trans (imageTree29 net f hf x hs)


end

private theorem selectorPrice29 {s : ℕ} {U : ℝ}
    (hs : 0 < s) (hu : 40 ≤ U) (hsu : (s : ℝ) ≤ U)
    (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (G : OrdinarySystem (ExtendedSites s)) (a : ℝ)
    (hn : ProbeNormal f.cost (extendedPosition s U) G a) :
    let p := fun i : ChainSites s => extendedPosition s U (.inl i)
    let price := f.cost (ChainSites s) p
      (fun i => i ∈ (Set.univ : Set (ChainSites s)) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2))
    0 ≤ price ∧ price ≤ min a 2 := by
  intro p price
  have sel := placedSelector081 G (Sum.inl : ChainSites s → ExtendedSites s)
  have eq : price = a * (log (G.placed (Sum.inl : ChainSites s → ExtendedSites s)
      (fun i => i ∈ (Set.univ : Set (ChainSites s)) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2))) / log 2) :=
    hn.placed (Sum.inl : ChainSites s → ExtendedSites s) _ _ (fullDiagonal_ne_zero _ _)
  refine ⟨?_,le_min ?_ ?_⟩
  · rw [eq]
    exact mul_nonneg hn.nonneg (div_nonneg (log_nonneg sel.1) (log_nonneg (by norm_num)))
  · rw [eq]
    exact mul_le_of_le_one_right hn.nonneg ((div_le_one (log_pos (by norm_num : (1:ℝ) < 2))).mpr
      (log_le_log (lt_of_lt_of_le zero_lt_one sel.1) sel.2))
  · have net := targetGeometry completeOrdinaryTargetsN6 (fun _ ht => ht.1)
    have htree := (stationActual059 hs hu hsu).2.2.2
    have hsq : ((U ^ 20)⁻¹)^2 ≤ (1/2 : ℝ)^2 := by
      have hpow : (2 : ℝ) ≤ U^20 :=
        (show (2 : ℝ) ≤ U by linarith).trans (le_self_pow₀ (by linarith) (by norm_num))
      apply pow_le_pow_left₀ (by positivity)
      rw [one_div]
      exact inv_anti₀ (by norm_num) hpow
    have hroot := sqrt_le_sqrt (show 1 + 4 * ((U ^ 20)⁻¹)^2 ≤ 4 by linarith)
    rw [show sqrt 4 = 2 by norm_num] at hroot
    exact (imageTree29_sites net f hf (chainPosition s U) htree).trans (by linarith)

/- 回接 Q484Recovery086 时，在 U29_count 计数之前调用 u29EvaluatedSelectorCharge。
   将 nodes084 用 Q484Recovery084 同一 w、Zfinal、q、M、R、L 的 grouped 展开消去，
   将 positive076 用 Q484Recovery076 在同一 f、G、a 的非零节点原价消去。
   两个标量只进选择权，节点估价始终针对未缩放的 chainOutput。 -/
theorem u29EvaluatedSelectorCharge {s d t : ℕ} {J C : Type}
    [Fintype J] [Nonempty J] [Fintype C] [DecidableEq C]
    (hs : 0 < s) (B D U : ℝ) (hu : 40 ≤ U) (hsu : (s : ℝ) ≤ U)
    (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (G : OrdinarySystem (ExtendedSites s)) (a : ℝ)
    (hn : ProbeNormal f.cost (extendedPosition s U) G a)
    (w₀ γ : ℝ) (hb : 0 ≤ w₀ - (t:ℝ)*γ/2)
    (b : ℕ) (q : J → GaussianInt[X])
    (M : J → (Fin s → Fin 2) → ℕ → Matrix C C GaussianInt[X])
    (R : J → Matrix C (EndIndex s d) GaussianInt[X])
    (L : J → Matrix (EndIndex s d) C GaussianInt[X])
    (Zfinal : StationStreams s d t → ℝ) :
    let N := t*(b+s*(b+b)+b)+b
    let e := streamEntries s d t
    let p := fun i : ChainSites s => extendedPosition s U (.inl i)
    let K := (Fin (2*N+1) × Bool) × J
    let z := fun k : K => laurentNodes N k.1.1
    let g := fun k : K => if k.1.2 then gaussianPlus else gaussianMinus
    let V := fun k : K => chainOutput (t := t)
      (fun bits i => (M k.2 bits i).map (gaussianEval (g k) (2*b) (z k)))
      ((R k.2).map (gaussianEval (g k) b (z k))) ((L k.2).map (gaussianEval (g k) b (z k)))
    ∀ w : Fin (2*N+1) → ℂ,
      (N : ℝ) ≤ (2 : ℝ) ^ (B * U) →
      (Fintype.card J : ℝ) ≤ (2 : ℝ) ^ (D * U) →
      grouped s d t (Zfinal ∘ e.symm) =
        (∑ k : K, (w k.1.1 / 2) • (gaussianEval (g k) b (z k) (q k.2) • V k)) →
      (∀ k : K, 0 < a → V k ≠ 0 →
        f.cost (ChainSites s) p (siteBasis s d t) (V k) ≤ w₀ - (t:ℝ)*γ/2) →
      grouped s d t (Zfinal ∘ e.symm) =
        (∑ k : K, ((w k.1.1 / 2) * gaussianEval (g k) b (z k) (q k.2)) • V k) ∧
      f.cost (ChainSites s) p (siteBasis s d t) (grouped s d t (Zfinal ∘ e.symm)) ≤
        w₀ - (t:ℝ)*γ/2 + 10*(max 0 (max B D) + 1)*U := by
  intro N e p K z g V w hN hJ nodes084 positive076
  let weight := fun k : K => (w k.1.1 / 2) * gaussianEval (g k) b (z k) (q k.2)
  have expand : grouped s d t (Zfinal ∘ e.symm) = ∑ k : K, weight k • V k := by
    simpa only [weight,mul_smul] using nodes084
  have single (k : K) : f.cost (ChainSites s) p (siteBasis s d t) (V k) ≤
      w₀ - (t:ℝ)*γ/2 := by
    by_cases h : V k = 0 ∨ a = 0
    · exact recoveredNodeBound071 f hf _ G a hn (V k) h w₀ γ (sub_nonneg.mp hb)
    exact positive076 k (lt_of_le_of_ne hn.nonneg (fun h₀ => h (.inr h₀.symm)))
      (fun hv => h (.inl hv))
  have sel := selectorPrice29 hs hu hsu f hf G a hn
  refine ⟨expand,?_⟩
  rw [mul_assoc (10 : ℝ)]
  exact recovery068_charge (J := J) N B D U (by linarith) hN hJ f hf p (siteBasis s d t)
    _ weight V expand _ hb single sel.1 (sel.2.trans (min_le_right _ _))

#print axioms u29EvaluatedSelectorCharge
end Q484.Spectral
