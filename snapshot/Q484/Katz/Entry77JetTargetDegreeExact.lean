import Q484.Katz.Entry77JetTargetDegree
import Q484.PositiveSection.ZeroDeriv
namespace Q484.Katz
open Q484.Height.MarkedProjection Q484.HeightFull MvPolynomial Q484.PositiveSection
open Q484.Readout Q484.Mixed
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {F L : Type} [Field F] [Field L] [Algebra L F] {d : ℕ}

private inductive Weight : ℕ → MvPolynomial Entry77Aug F → Prop where
  | const (n : ℕ) (c : F) : Weight n (C c)
  | point (i : Entry77Vars) : Weight 0 (X (.inl i))
  | param (i : Fin 2 × Fin 2) : Weight 1 (X (.inr i))
  | add {n p q} : Weight n p → Weight n q → Weight n (p+q)
  | mul {m n p q} : Weight m p → Weight n q → Weight (m+n) (p*q)

private theorem Weight.zero (n : ℕ) : Weight n (0 : MvPolynomial Entry77Aug F) := by
  simpa only [map_zero] using Weight.const n (0:F)

private theorem Weight.left {n} {p q : MvPolynomial Entry77Aug F}
    (hp : Weight 0 p) (hq : Weight n q) : Weight n (p*q) := by
  simpa only [zero_add] using hp.mul hq

private theorem Weight.sub {n} {p q : MvPolynomial Entry77Aug F}
    (hp : Weight n p) (hq : Weight n q) : Weight n (p-q) := by
  simpa only [map_neg,map_one,neg_one_mul,sub_eq_add_neg] using
    hp.add ((Weight.const 0 (-1:F)).left hq)

private theorem Weight.bound {n} {p : MvPolynomial Entry77Aug F} (hp : Weight n p)
    (z : Entry77Vars → F) :
    (aeval (Sum.elim (C ∘ z) (X : Fin 2 × Fin 2 → MvPolynomial (Fin 2 × Fin 2) F)) p).totalDegree ≤ n := by
  induction hp with
  | const n c => simp [aeval_C, algebraMap_eq]
  | point t => simp
  | param t => simp
  | add _ _ hp hq => rw [map_add]; exact (totalDegree_add _ _).trans (max_le hp hq)
  | mul _ _ hp hq => rw [map_mul]; exact (totalDegree_mul _ _).trans (Nat.add_le_add hp hq)

private theorem Weight.field (g₂ : Entry77Axes → L) (a : Fin d → Frame Entry77Labels L)
    (j : Fin d) (t : Entry77Aug) : Weight 1 (entry77JetTargetField (F:=F) g₂ a j t) := by
  rcases t with ⟨⟨⟩,_|(_|⟨i,r⟩|⟨⟨_,b⟩,_⟩)⟩ | k
  · exact Weight.zero _
  · exact Weight.const _ _
  · have hv (b : Fin 2) : Weight 1 (entry77JetVelocity (F:=F) (a j) i b) := by
      rcases i with ⟨_|⟨⟩,i⟩
      · exact Weight.const _ _
      · simp only [entry77JetVelocity,Fin.sum_univ_two]
        exact Weight.add ((Weight.param _).mul (Weight.const 0 _))
          ((Weight.param _).mul (Weight.const 0 _))
    have hc : Weight 0 (6 : MvPolynomial Entry77Aug F) := by
      simpa only [map_ofNat] using Weight.const 0 (6:F)
    simp only [entry77JetTargetField]
    split_ifs
    · exact (Weight.point _).left (hv 0)
    · rw [pow_two]
      exact (Weight.sub (hc.left ((Weight.point _).left (Weight.point _)))
        (Weight.const _ _)).left (hv 0)
    · exact ((Weight.point _).left (hv 0)).add (hv 1)
  · exact Empty.elim b
  · exact Weight.zero _

private theorem Weight.step (g₂ : Entry77Axes → L) (a : Fin d → Frame Entry77Labels L)
    (j : Fin d) {n} {p : MvPolynomial Entry77Aug F} (hp : Weight n p) :
    Weight (n+1) (zeroWordD (entry77JetTargetField g₂ a) j p) := by
  have hx (t : Entry77Aug) : zeroWordD (entry77JetTargetField (F:=F) g₂ a) j (X t) =
      entry77JetTargetField g₂ a j t := by
    rw [zeroWordD_apply, Finset.sum_eq_single t, pderiv_X_self, mul_one]
    · intro b _ hb
      rw [pderiv_X_of_ne (Ne.symm hb), mul_zero]
    · simp
  induction hp with
  | const n c => simp only [zeroWordD_apply,pderiv_C,mul_zero,Finset.sum_const_zero]; exact Weight.zero _
  | point t => rw [hx]; exact Weight.field _ _ _ _
  | param t => rw [hx]; exact Weight.zero _
  | add _ _ hp hq => rw [map_add]; exact hp.add hq
  | @mul m n p q hp hq ip iq =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact Weight.add (by simpa only [Nat.add_assoc] using hp.mul iq)
      (by simpa only [← Nat.add_assoc, Nat.add_comm n m] using hq.mul ip)

theorem entry77JetTargetPoly_degree (v : Values (F:=F) Entry77Labels)
    (g₂ : Entry77Axes → L) (a : Fin d → Frame Entry77Labels L)
    (q : MvPolynomial Entry77Vars F) (k : Fin d → ℕ) :
    (entry77JetTargetPoly v g₂ a q k).totalDegree ≤ ∑ i, k i := by
  have hq : Weight 0 (rename Sum.inl q) := by
    induction q using MvPolynomial.induction_on with
    | C c => rw [rename_C]; exact Weight.const _ _
    | add _ _ hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul,rename_X]; exact hp.left (Weight.point _)
  have hw {n : ℕ} (w : Fin n → Fin d) {m} {p : MvPolynomial Entry77Aug F} (hp : Weight m p) :
      Weight (m+n) (wordDeriv (fun i => zeroWordD (entry77JetTargetField g₂ a) i) w p) := by
    induction n generalizing m p with
    | zero => exact hp
    | succ n ih =>
      rw [wordDeriv,show m+(n+1) = m+1+n by omega]
      exact ih _ (Weight.step g₂ a (w 0) hp)
  unfold entry77JetTargetPoly entry77JetPolynomial mixedJetPoly zeroWordSum wordCoefficient
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun w _ => ?_)
  split
  · have h := hw w hq
    rw [zero_add] at h
    exact ((Weight.const 0 _).left h).bound _
  · simp
#print axioms entry77JetTargetPoly_degree
end Q484.Katz
