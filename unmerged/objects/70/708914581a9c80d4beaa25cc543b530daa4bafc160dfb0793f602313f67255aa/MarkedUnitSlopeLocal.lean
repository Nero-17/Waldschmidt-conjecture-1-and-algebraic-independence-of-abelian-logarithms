import Q484.HeightFull.MarkedUnitWindows
import Q484.HeightFull.MarkedUnitInverse

namespace Q484.Height.MarkedUnit
variable {G L : Type} [AddCommGroup G] [NormedField L]

def LocalInverse (H X : G → L) (M : G → G → L) (q u v : G) (s : L) (R : ℝ) : Prop :=
  ∃ d : G, (markedCocycle H u v)⁻¹ =
    s * (M d (q-d) - M u d - M v (q-d) - M (u+d) (v+(q-d))) ∧
    SlopeControl X M R d (q-d) ∧ SlopeControl X M R u d ∧
    SlopeControl X M R v (q-d) ∧ SlopeControl X M R (u+d) (v+(q-d))

theorem localInverseWindow (H X : G → L) (M : G → G → L) (q u v : G) (s : L) (R : ℝ)
    (t : Fin 3 → G) (hu : u ≠ 0) (hv : v ≠ 0) (hq : q ≠ 0) (ht : u+v+q ≠ 0)
    (hinj : Function.Injective t) (ha : ∀ i, t i ≠ 0) (hb : ∀ i, t i ≠ q)
    (hX : pairWindow q t X R u v)
    (hs : ∀ x y, validPair {0} x y → M x y ^ 2 = X x + X y + X (x+y))
    (hF : ∀ i, let d := t i
      validPair {0} d (q-d) → validPair {0} u d → validPair {0} v (q-d) →
      validPair {0} (u+d) (v+(q-d)) → (markedCocycle H u v)⁻¹ =
        s * (M d (q-d) - M u d - M v (q-d) - M (u+d) (v+(q-d)))) :
    LocalInverse H X M q u v s R := by
  classical
  obtain ⟨i,a,b,c,e⟩ := triple_choice u v q hu hv hq ht t hinj ha hb
  have hd : t i ∈ slopeWindow q t := Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simp⟩)
  have he : q-t i ∈ slopeWindow q t := Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simp⟩)
  have hz : (0 : G) ∈ slopeWindow q t := by simp [slopeWindow]
  have hq' : q ∈ slopeWindow q t := by simp [slopeWindow]
  have d₁ : ‖X (t i)‖ ≤ R := by
    simpa using (hX 0 (by simp) _ hd (by simpa using ha i)).1
  have d₂ : ‖X (q-t i)‖ ≤ R := by
    simpa using (hX 0 (by simp) _ he (by simpa using a.2.1)).1
  have d₃ := (hX u (by simp) _ hd (by simpa using b.2.2)).1
  have d₄ := (hX v (by simp) _ he (by simpa using c.2.2)).1
  refine ⟨t i,hF i a b c e,⟨hs _ _ a,d₁,d₂,?_⟩,⟨hs _ _ b,?_,d₁,d₃⟩,
    ⟨hs _ _ c,?_,d₂,d₄⟩,⟨hs _ _ e,d₃,d₄,?_⟩⟩
  · rw [show t i + (q-t i) = q by abel]
    simpa using (hX 0 (by simp) _ hq' (by simpa using hq)).1
  · simpa using (hX u (by simp) _ hz (by simpa using hu)).1
  · simpa using (hX v (by simp) _ hz (by simpa using hv)).1
  · rw [show u+t i+(v+(q-t i)) = u+v+q by abel]
    exact (hX (u+v) (by simp) _ hq' ht).1

variable (H X : G → L) (M : G → G → L) (q u v : G) (s r : L) (R D : ℝ)
#print axioms localInverseWindow
variable (hs : s ≠ 0) (h2 : (2 : L) ≠ 0) (hr : r ≠ 0)
    (hu : H u * H (-u) = s^2 * (X q - X u))
    (hv : H v * H (-v) = s^2 * (X q - X v))
    (hw : H (u+v) * H (-(u+v)) = s^2 * (X q - X (u+v)))
    (hn : markedCocycle H (-u) (-v) ≠ 0)
    (bu : InputSlopes (X u) (X q) r R) (bv : InputSlopes (X v) (X q) r R)
    (bw : ‖X q - X (u+v)‖ ≤ D)
    (hf : LocalInverse H X M q u v s R) (hb : LocalInverse H X M q (-u) (-v) s R)

include hs h2 hr hu hv hw hn bu bv bw hf hb in
theorem cocycleLocalBound :
    max ‖markedCocycle H u v‖ ‖(markedCocycle H u v)⁻¹‖ ≤
      max (‖s⁻¹‖^2 * (max D (2 * Real.sqrt (3*R) / ‖r‖))^3) 1 * (‖s‖ * (4 * Real.sqrt (3*R))) := by
  have aux (x y : G) (h : LocalInverse H X M q x y s R) :
      ‖(markedCocycle H x y)⁻¹‖ ≤ ‖s‖ * (4 * Real.sqrt (3*R)) := by
    obtain ⟨d,he,a,b,c,e⟩ := h
    rw [he,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add a.bound b.bound)) c.bound))
      e.bound).trans ?_)
    linarith
  have ha := aux u v hf
  have hp := (norm_nonneg _).trans ha
  refine max_le ((cocycleSlopeBound H X q u v s r R _ D hs h2 hr hu hv hw hn
    (aux (-u) (-v) hb) bu bv bw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)) ?_
  exact ha.trans (le_mul_of_one_le_left hp (le_max_right _ _))

#print axioms cocycleLocalBound

include hs h2 hr hu hv hw hn bu bv bw hf hb in
theorem cocycleLocalUltra [IsUltrametricDist L] :
    max ‖markedCocycle H u v‖ ‖(markedCocycle H u v)⁻¹‖ ≤
      max (‖s⁻¹‖^2 * (max D (Real.sqrt R / ‖r‖))^3) 1 * (‖s‖ * Real.sqrt R) := by
  have aux (x y : G) (h : LocalInverse H X M q x y s R) :
      ‖(markedCocycle H x y)⁻¹‖ ≤ ‖s‖ * Real.sqrt R := by
    obtain ⟨d,he,a,b,c,e⟩ := h
    rw [he,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have sub (x y : L) (hx : ‖x‖ ≤ Real.sqrt R) (hy : ‖y‖ ≤ Real.sqrt R) :
        ‖x-y‖ ≤ Real.sqrt R := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))
    exact sub _ _ (sub _ _ (sub _ _ a.ultra b.ultra) c.ultra) e.ultra
  have ha := aux u v hf
  have hp := (norm_nonneg _).trans ha
  refine max_le ((cocycleSlopeUltra H X q u v s r R _ D hs h2 hr hu hv hw hn
    (aux (-u) (-v) hb) bu bv bw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)) ?_
  exact ha.trans (le_mul_of_one_le_left hp (le_max_right _ _))

#print axioms cocycleLocalUltra
theorem pairWindow.neg {q u v : G} {t : Fin 3 → G} {X : G → L} {R : ℝ}
    (h : pairWindow q t X R u v) : pairWindow q t X R (-u) (-v) := by
  classical
  intro z hz w hw hn
  have hx : -z = 0 ∨ -z = u ∨ -z = v ∨ -z = u+v := by
    rcases hz with rfl|rfl|rfl|rfl <;> simp [neg_add,add_comm]
  have hm : -w ∈ slopeWindow q t := by
    simp only [slopeWindow,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_biUnion] at hw ⊢
    rcases hw with (rfl|rfl|rfl)|⟨i,hi,h₁⟩
    · simp
    · simp
    · simp
    · right
      refine ⟨i,hi,?_⟩
      rcases h₁ with rfl|rfl|rfl|rfl <;> simp
  have a := h (-z) hx (-w) hm (by simpa only [neg_add] using neg_ne_zero.mpr hn)
  simp only [← neg_add,neg_neg] at a
  exact a.symm

#print axioms pairWindow.neg
end Q484.Height.MarkedUnit



