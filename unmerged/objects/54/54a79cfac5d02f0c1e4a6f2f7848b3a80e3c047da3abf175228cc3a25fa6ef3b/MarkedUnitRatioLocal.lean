import Q484.HeightFull.MarkedUnitSlopeLocal

namespace Q484.Height.MarkedUnit
variable {G L : Type} [AddCommGroup G] [NormedField L]
theorem ratioInverseWindow (X : G → L) (M : G → G → L) (q u v : G) (k : L) (R : ℝ)
    (t : Fin 3 → G) (hu : u ≠ 0) (hv : v ≠ 0) (hq : q ≠ 0) (ht : u+v+q ≠ 0)
    (hinj : Function.Injective t) (ha : ∀ i, t i ≠ 0) (hb : ∀ i, t i ≠ q)
    (hX : pairWindow q t X R u v)
    (hs : ∀ x y, validPair {0} x y → M x y ^ 2 = X x + X y + X (x+y))
    (hF : ∀ i, let d := t i
      validPair {0} d (q-d) → validPair {0} u d → validPair {0} v (q-d) →
      validPair {0} (u+d) (v+(q-d)) → k⁻¹ =
        (M d (q-d) - M u d - M v (q-d) - M (u+d) (v+(q-d)))) :
    ‖k⁻¹‖ ≤ 4 * Real.sqrt (3*R) ∧ (∀ [IsUltrametricDist L], ‖k⁻¹‖ ≤ Real.sqrt R) := by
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
  have sa : SlopeControl X M R (t i) (q-t i) := by
    refine ⟨hs _ _ a,d₁,d₂,?_⟩
    rw [show t i + (q-t i) = q by abel]
    simpa using (hX 0 (by simp) _ hq' (by simpa using hq)).1
  have sb : SlopeControl X M R u (t i) :=
    ⟨hs _ _ b,by simpa using (hX u (by simp) _ hz (by simpa using hu)).1,d₁,d₃⟩
  have sc : SlopeControl X M R v (q-t i) :=
    ⟨hs _ _ c,by simpa using (hX v (by simp) _ hz (by simpa using hv)).1,d₂,d₄⟩
  have se : SlopeControl X M R (u+t i) (v+(q-t i)) := by
    refine ⟨hs _ _ e,d₃,d₄,?_⟩
    rw [show u+t i+(v+(q-t i)) = u+v+q by abel]
    exact (hX (u+v) (by simp) _ hq' ht).1
  rw [hF i a b c e]
  constructor
  · refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add sa.bound sb.bound)) sc.bound))
      se.bound).trans ?_)
    linarith
  · intro inst
    have sub (x y : L) (hx : ‖x‖ ≤ Real.sqrt R) (hy : ‖y‖ ≤ Real.sqrt R) :
        ‖x-y‖ ≤ Real.sqrt R := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))
    exact sub _ _ (sub _ _ (sub _ _ sa.ultra sb.ultra) sc.ultra) se.ultra

theorem ratioBound {c b x y z : L} {A B : ℝ}
    (hb : b ≠ 0) (hp : c*b = z/(x*y))
    (hc : ‖c⁻¹‖ ≤ A) (hr : ‖b⁻¹‖ ≤ A)
    (hx : ‖x⁻¹‖ ≤ B) (hy : ‖y⁻¹‖ ≤ B) (hz : ‖z‖ ≤ B) :
    max ‖c‖ ‖c⁻¹‖ ≤ max (B^3) 1 * A := by
  have hA := (norm_nonneg _).trans hc
  have hB := (norm_nonneg _).trans hz
  refine max_le ?_ (hc.trans (le_mul_of_one_le_left hA (le_max_right _ _)))
  have e := congrArg (fun a => a * b⁻¹) hp
  rw [mul_inv_cancel_right₀ hb] at e
  rw [e,div_eq_mul_inv,mul_inv,norm_mul,norm_mul,norm_mul]
  calc
    _ ≤ B * (B * B) * A := by gcongr
    _ = B^3 * A := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hA

def ratioFormula (M : G → G → L) (q u v : G) (t : Fin 3 → G) (k : L) : Prop :=
  ∀ i, let d := t i
    validPair {0} d (q-d) → validPair {0} u d → validPair {0} v (q-d) →
    validPair {0} (u+d) (v+(q-d)) → k⁻¹ =
      M d (q-d) - M u d - M v (q-d) - M (u+d) (v+(q-d))

theorem ratioLocal (X : G → L) (M : G → G → L) (q u v : G) (t : Fin 3 → G)
    (c b r : L) (R : ℝ) (hb : b ≠ 0)
    (hp : c*b = (X q-X (u+v))/((X q-X u)*(X q-X v)))
    (h2 : (2 : L) ≠ 0) (hr : r ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hq : q ≠ 0) (hw : u+v ≠ 0)
    (ht : u+v+q ≠ 0) (ht' : -u + -v + q ≠ 0)
    (hinj : Function.Injective t) (ha : ∀ i, t i ≠ 0) (he : ∀ i, t i ≠ q)
    (hX : pairWindow q t X R u v)
    (hs : ∀ x y, validPair {0} x y → M x y ^ 2 = X x + X y + X (x+y))
    (hf : ratioFormula M q u v t c) (hg : ratioFormula M q (-u) (-v) t b)
    (bu : InputSlopes (X u) (X q) r R) (bv : InputSlopes (X v) (X q) r R) :
    max ‖c‖ ‖c⁻¹‖ ≤ max ((max (2*R) (2*Real.sqrt (3*R)/‖r‖))^3) 1 *
      (4*Real.sqrt (3*R)) ∧
    (∀ [IsUltrametricDist L], max ‖c‖ ‖c⁻¹‖ ≤ max ((max R (Real.sqrt R/‖r‖))^3) 1 *
      Real.sqrt R) := by
  have f := ratioInverseWindow X M q u v c R t hu hv hq ht hinj ha he hX hs hf
  have g := ratioInverseWindow X M q (-u) (-v) b R t (neg_ne_zero.mpr hu)
    (neg_ne_zero.mpr hv) hq ht' hinj ha he hX.neg hs hg
  have hQ : ‖X q‖ ≤ R := by
    simpa using (hX 0 (by simp) q (by simp [slopeWindow]) (by simpa using hq)).1
  have hW : ‖X (u+v)‖ ≤ R := by
    simpa using (hX (u+v) (by simp) 0 (by simp [slopeWindow]) (by simpa using hw)).1
  constructor
  · have aux (x : L) (h : InputSlopes x (X q) r R) :
        ‖(X q - x)⁻¹‖ ≤ 2 * Real.sqrt (3*R) / ‖r‖ := by
      obtain ⟨hx,y,m,n,a,d,hm,hn,hma,hnb,X₁,Q₁,A₁,B₁⟩ := h
      rw [← one_div]
      exact slopeInverseBound x y (X q) r m n a d h2 hx hr hm hn hma hnb R X₁ Q₁ A₁ B₁
    exact ratioBound hb hp f.1 g.1 ((aux _ bu).trans (le_max_right _ _))
      ((aux _ bv).trans (le_max_right _ _))
      ((norm_sub_le _ _).trans ((show ‖X q‖ + ‖X (u+v)‖ ≤ 2*R by linarith).trans
        (le_max_left _ _)))
  · intro inst
    have aux (x : L) (h : InputSlopes x (X q) r R) :
        ‖(X q - x)⁻¹‖ ≤ Real.sqrt R / ‖r‖ := by
      obtain ⟨hx,y,m,n,a,d,hm,hn,hma,hnb,X₁,Q₁,A₁,B₁⟩ := h
      rw [← one_div]
      exact slopeInverseUltra x y (X q) r m n a d h2 hx hr hm hn hma hnb R X₁ Q₁ A₁ B₁
    refine ratioBound hb hp f.2 g.2 ((aux _ bu).trans (le_max_right _ _))
      ((aux _ bv).trans (le_max_right _ _)) ?_
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      ((max_le hQ (by rwa [norm_neg])).trans (le_max_left _ _))

#print axioms ratioLocal
end Q484.Height.MarkedUnit
