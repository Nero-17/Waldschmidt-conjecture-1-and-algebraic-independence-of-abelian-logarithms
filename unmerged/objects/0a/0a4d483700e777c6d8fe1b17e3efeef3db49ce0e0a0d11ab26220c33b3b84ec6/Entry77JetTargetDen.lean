import Q484.Katz.Entry77JetTargetDenWord
import Q484.Katz.Entry77JetTargetDegree
namespace Q484.Katz
open Q484.Height.MarkedProjection Q484.HeightFull MvPolynomial Q484.CrystalFull
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {F L : Type} [Field F] [CharZero F] [Field L] [Algebra L F] {d : ℕ}

theorem entry77JetTargetField_den (A : Subring F) (g₂ : Entry77Axes → L)
    (a : Fin d → Frame Entry77Labels L) (s g : ℕ)
    (hs : ∀ j, (s:F)*algebraMap L F (a j).scalar ∈ A)
    (hz : ∀ j i, (s:F)*algebraMap L F ((a j).z i) ∈ A)
    (ht : ∀ j i, (s:F)*algebraMap L F ((a j).t i) ∈ A)
    (hg : ∀ i, (g:F)*(algebraMap L F (g₂ i)/2) ∈ A)
    (j : Fin d) (t : Entry77Aug) :
    C ((s*g:ℕ):F)*entry77JetTargetField g₂ a j t ∈ jetIntegral _ A := by
  let R := jetIntegral Entry77Aug A
  have hgc : C (g:F) ∈ R := jetIntegral_C A (jet_nat_mem A g)
  have mul {w u : MvPolynomial Entry77Aug F} (hw : C (g:F)*w ∈ R)
      (hu : C (s:F)*u ∈ R) : C ((s*g:ℕ):F)*(w*u) ∈ R := by
    rw [Nat.cast_mul,map_mul,mul_comm (C (s:F)),mul_mul_mul_comm]
    exact R.mul_mem hw hu
  have lift {u : MvPolynomial Entry77Aug F} (hu : C (s:F)*u ∈ R) :
      C ((s*g:ℕ):F)*u ∈ R := by
    rw [Nat.cast_mul,map_mul,mul_comm (C (s:F)),mul_assoc]
    exact R.mul_mem hgc hu
  rcases t with ⟨⟨⟩,_|(_|⟨i,r⟩|⟨⟨_,b⟩,_⟩)⟩ | k
  · simp [entry77JetTargetField]
  · apply lift
    rw [entry77JetTargetField,← map_mul]
    exact jetIntegral_C A (hs j)
  · let w := fun t => X (Sum.inl (entry77JetSlot i t) : Entry77Aug) (R:=F)
    let u := entry77JetVelocity (F:=F) (a j) i
    have hw (t) : w t ∈ R := jetIntegral_X A _
    have hu (t) : C (s:F)*u t ∈ R := by
      let v := ![algebraMap L F ((a j).z i),algebraMap L F ((a j).t i)]
      have hv (k : Fin 2) : C (s:F)*C (v k) ∈ R := by
        rw [← map_mul]
        apply jetIntegral_C
        fin_cases k
        · exact hz j i
        · exact ht j i
      unfold u entry77JetVelocity
      split
      · exact hv t
      · rw [Finset.mul_sum]
        apply R.sum_mem
        intro k _
        rw [mul_left_comm]
        exact R.mul_mem (jetIntegral_X A _) (hv k)
    simp only [entry77JetTargetField]
    split_ifs
    · exact mul (R.mul_mem hgc (hw 1)) (hu 0)
    · refine mul ?_ (hu 0)
      rw [mul_sub,← map_mul]
      exact R.sub_mem (R.mul_mem hgc (R.mul_mem (by simpa using R.natCast_mem 6)
        (R.pow_mem (hw 0) 2))) (jetIntegral_C A (hg i))
    · rw [mul_add]
      exact R.add_mem (mul (R.mul_mem hgc (hw 0)) (hu 0)) (lift (hu 1))
  · exact Empty.elim b
  · simp [entry77JetTargetField]

theorem entry77JetTargetDen (A : Subring F) (v : Values (F:=F) Entry77Labels)
    (g₂ : Entry77Axes → L) (a : Fin d → Frame Entry77Labels L)
    (q : MvPolynomial Entry77Vars F) (b s g z J : ℕ)
    (hq : C (b:F)*q ∈ jetIntegral _ A)
    (hs : ∀ j, (s:F)*algebraMap L F (a j).scalar ∈ A)
    (hz : ∀ j i, (s:F)*algebraMap L F ((a j).z i) ∈ A)
    (ht : ∀ j i, (s:F)*algebraMap L F ((a j).t i) ∈ A)
    (hg : ∀ i, (g:F)*(algebraMap L F (g₂ i)/2) ∈ A)
    (hx : (z:F)*v.X ∈ A) (hw : ∀ i, (z:F)*v.W i ∈ A)
    (hw' : ∀ i, (z:F)*v.W' i ∈ A) (hb : ∀ i, (z:F)*v.B i ∈ A)
    (k : Fin d → ℕ) (hk : ∑ i,k i ≤ J) :
    C ((b*(s*g)^J*J.factorial*z^(q.totalDegree+J*3):ℕ):F) *
      entry77JetTargetPoly v g₂ a q k ∈ jetIntegral _ A := by
  let p : MvPolynomial Entry77Aug F := rename Sum.inl q
  have hp : C (b:F)*p ∈ jetIntegral _ A := by
    unfold p
    rw [← rename_C (Sum.inl : Entry77Vars → Entry77Aug),← map_mul]
    intro l
    by_cases hl : (rename (Sum.inl : Entry77Vars → Entry77Aug) (C (b:F)*q)).coeff l = 0
    · rw [hl]; exact A.zero_mem
    obtain ⟨t,rfl,_⟩ := coeff_rename_ne_zero _ _ _ hl
    rw [coeff_rename_mapDomain _ Sum.inl_injective]
    exact hq t
  have Z : ∀ t, (z:F)*entry77JetTargetInitial v t ∈ A := by
    rintro ⟨⟨⟩,_|(_|⟨⟨_|⟨⟩,i⟩,r⟩|⟨⟨_,j⟩,_⟩)⟩
    · simpa [entry77JetTargetInitial] using jet_nat_mem A z
    · exact hx
    · fin_cases r <;> first | exact hw _ | exact hw' _ | exact hb _
    · fin_cases r <;> first | exact hw _ | exact hw' _ | exact hb _
    · exact Empty.elim j
  let y := Sum.elim (C ∘ entry77JetTargetInitial v) (X : Fin 2 × Fin 2 → MvPolynomial (Fin 2 × Fin 2) F)
  have hy : ∀ t, C (z:F)*y t ∈ jetIntegral _ A := by
    rintro (t|t)
    · simp only [y,Sum.elim_inl,Function.comp_apply,← map_mul]
      exact jetIntegral_C A (Z t)
    · exact (jetIntegral _ A).mul_mem (jetIntegral_C A (jet_nat_mem A z)) (jetIntegral_X A t)
  obtain ⟨hm,hd⟩ := entry77JetDenMixed A (entry77JetTargetField g₂ a) p b (s*g) 3 J hp
    (entry77JetTargetField_den A g₂ a s g hs hz ht hg) (entry77JetTargetField_degree g₂ a) k hk
  have h := jetIntegral_aeval A (z:F) (jet_nat_mem A z) y hy _ hm (q.totalDegree+J*3)
    ((totalDegree_mul _ _).trans (by
      rw [totalDegree_C,zero_add]
      exact hd.trans (Nat.add_le_add_left (show J*3 ≤ J*3 from le_rfl) _ |>.trans
        (Nat.add_le_add_right (totalDegree_rename_le _ _) _))))
  rw [map_mul,aeval_C] at h
  unfold entry77JetTargetPoly entry77JetPolynomial
  rw [Nat.cast_mul,Nat.cast_pow,map_mul,mul_comm (C _),mul_assoc]
  exact h
#print axioms entry77JetTargetDen
end Q484.Katz
