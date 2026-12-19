import Q484.CrystalFull.ManyRead
import Q484.JointCrystal.CurveFullWindow

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Stopping Q484.General Q484.Scales Filter
open Q484.Main (stageSize primeWindowSet primeWindow_mem)
variable {σ : Type} [DecidableEq σ] [Fintype σ]

theorem manySelect_symmetry (h : ℕ) (F : Frame ℂ) (U : σ → Frame ℂ) :
    ∀ f ∈ symmetryForms (Letter σ) (2*h), integralForm ℂ f (pairColumn h F U) = 0 := by
  rintro f ⟨w,π,rfl⟩
  rw [equality_form,sub_eq_zero]
  exact (Equiv.prod_comp π (fun i => pairEntry F U (w i))).symm

theorem manySelect_entry {ι : Type} (h : ℕ) (A : Frame ℂ) (U : ι → Frame ℂ)
    (hf : A.det ≠ 0) : ∃ e : Words ι h, pairColumn h A U e ≠ 0 := by
  have ne : ∃ r c, A r c ≠ 0 := by
    by_contra! hz
    apply hf
    simp [Matrix.det_fin_two,hz]
  obtain ⟨r,c,hn⟩ := ne
  refine ⟨fun _ => (none,r,c),?_⟩
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => hn

theorem manySelect_full_ne (h : ℕ) (e : Words σ h) (F : Frame ℂ) (U : σ → Frame ℂ)
    (ne : pairColumn h F U e ≠ 0) {k l b : ℕ} (hk : 0 < k) (hl : l.Prime) (hb : 0 < b) :
    let d := Fintype.card (Words σ h)
    let initial := symmetryForms (Letter σ) (2*h)
    ∃ (j q : ℕ → ℕ) (P : ℕ → Finset ℕ),
      Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop ∧
      (∀ᶠ r in atTop, DenseSelectedAt e (pairColumn h F U) initial k l b d r (j r) (q r) (P r)) ∧
      (∀ r, P r = primeWindowSet (window b r (j r))) ∧
      (∀ r, ∀ t : ↥(P r), Fact t.val.Prime) := by
  intro d initial
  obtain ⟨j,q,ht,hd,sel⟩ := dense_selected_sequence e (pairColumn h F U) ne initial
    (fun _ hf i => Q484.Main.symmetric_form_bound hf i) (manySelect_symmetry h F U)
    hk hl rfl hb (show (0:ℝ) < 1 from zero_lt_one)
    (fun r s => primeWindowSet (window b r s))
    (Eventually.of_forall fun _ _ _ => ⟨fun _ h => h,by simp only [one_mul,le_refl]⟩)
  refine ⟨j,q,fun r => primeWindowSet (window b r (j r)),ht,hd,sel,fun _ => rfl,?_⟩
  exact fun _ t => ⟨(primeWindow_mem t.property).2.2⟩

theorem manySelect_ne (h : ℕ) (e : Words σ h) (F : Frame ℂ) (U : σ → Frame ℂ)
    (ne : pairColumn h F U e ≠ 0) {k l b : ℕ} (hk : 0 < k) (hl : l.Prime) (hb : 0 < b) :
    let d := Fintype.card (Words σ h)
    let initial := symmetryForms (Letter σ) (2*h)
    ∃ (j q : ℕ → ℕ) (P : ℕ → Finset ℕ),
      (∀ᶠ r in atTop, DenseSelectedAt e (pairColumn h F U) initial k l b d r (j r) (q r) (P r)) ∧
      (∀ᶠ r in atTop, P r = primeWindowSet (window b r (j r))) ∧
      (∀ r, ∀ t : ↥(P r), Fact t.val.Prime) := by
  obtain ⟨j,q,P,_,_,sel,eq,primes⟩ := manySelect_full_ne h e F U ne hk hl hb
  exact ⟨j,q,P,sel,Eventually.of_forall eq,primes⟩

theorem manySelect_full (h : ℕ) (e : Words σ h) (F : Frame ℂ) (U : σ → Frame ℂ)
    (one : pairColumn h F U e = 1) {k l b : ℕ} (hk : 0 < k) (hl : l.Prime) (hb : 0 < b) :
    let d := Fintype.card (Words σ h)
    let initial := symmetryForms (Letter σ) (2*h)
    ∃ (j q : ℕ → ℕ) (P : ℕ → Finset ℕ),
      Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop ∧
      (∀ᶠ r in atTop, DenseSelectedAt e (pairColumn h F U) initial k l b d r (j r) (q r) (P r)) ∧
      (∀ r, P r = primeWindowSet (window b r (j r))) ∧
      (∀ r, ∀ t : ↥(P r), Fact t.val.Prime) := by
  exact manySelect_full_ne h e F U (one.trans_ne one_ne_zero) hk hl hb

theorem manySelect (h : ℕ) (e : Words σ h) (F : Frame ℂ) (U : σ → Frame ℂ)
    (one : pairColumn h F U e = 1) {k l b : ℕ} (hk : 0 < k) (hl : l.Prime) (hb : 0 < b) :
    let d := Fintype.card (Words σ h)
    let initial := symmetryForms (Letter σ) (2*h)
    ∃ (j q : ℕ → ℕ) (P : ℕ → Finset ℕ),
      (∀ᶠ r in atTop, DenseSelectedAt e (pairColumn h F U) initial k l b d r (j r) (q r) (P r)) ∧
      (∀ᶠ r in atTop, P r = primeWindowSet (window b r (j r))) ∧
      (∀ r, ∀ t : ↥(P r), Fact t.val.Prime) := by
  exact manySelect_ne h e F U (one.trans_ne one_ne_zero) hk hl hb

end Q484.JointCrystal
