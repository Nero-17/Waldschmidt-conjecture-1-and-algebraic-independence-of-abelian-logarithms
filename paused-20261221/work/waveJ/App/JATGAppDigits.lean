import Q484.Perimeter.ScalarTriangleNetwork

namespace Q484.Perimeter.Digits1513

def code (d : ℕ) : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, x => x 0 + 2 * d * code d n (fun i => x i.succ)

theorem code_lt (d n : ℕ) (x : Fin n → ℕ) (hx : ∀ i, x i < d) :
    code d n x < (2*d)^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    have ht := ih (fun i => x i.succ) (fun i => hx i.succ)
    have hm := Nat.mul_le_mul_left (2*d) (Nat.succ_le_of_lt ht)
    rw [Nat.mul_succ] at hm
    rw [code, pow_succ']
    have := hx 0
    omega

theorem noCarry (d n : ℕ) (x y z : Fin n → ℕ)
    (hx : ∀ i, x i < d) (hy : ∀ i, y i < d) (hz : ∀ i, z i < d)
    (he : code d n x + code d n z = code d n y + code d n y) :
    ∀ i, x i + z i = y i + y i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    have hx0 := hx 0
    have hy0 := hy 0
    have hz0 := hz 0
    have h₁ : x 0 + z 0 < 2*d := by omega
    have h₂ : y 0 + y 0 < 2*d := by omega
    have hsplit :
        x 0 + z 0 + 2*d*(code d n (fun i => x i.succ) + code d n (fun i => z i.succ)) =
        y 0 + y 0 + 2*d*(code d n (fun i => y i.succ) + code d n (fun i => y i.succ)) := by
      simp only [code] at he
      simp only [mul_add]
      omega
    have hzero : x 0 + z 0 = y 0 + y 0 := by
      have hm := congrArg (fun a : ℕ => a % (2*d)) hsplit
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] using hm
    rw [hzero] at hsplit
    have ht := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*d) (Nat.add_left_cancel hsplit)
    intro i
    refine Fin.cases hzero ?_ i
    exact ih (fun i => x i.succ) (fun i => y i.succ) (fun i => z i.succ)
      (fun i => hx i.succ) (fun i => hy i.succ) (fun i => hz i.succ) ht

def encode {d : ℕ} (x : Fin d → Fin d) := code d d (fun i => (x i).val)
def energy {d : ℕ} (x : Fin d → Fin d) := ∑ i, (x i).val ^ 2

theorem strictLayer {d : ℕ} (x y z : Fin d → Fin d)
    (hxy : energy x = energy y) (hzy : energy z = energy y)
    (he : encode x + encode z = encode y + encode y) : x = y := by
  have h := noCarry d d (fun i => (x i).val) (fun i => (y i).val) (fun i => (z i).val)
    (fun i => (x i).isLt) (fun i => (y i).isLt) (fun i => (z i).isLt) he
  have bound (i : Fin d) : (y i).val ^ 2 + (y i).val ^ 2 ≤ (x i).val ^ 2 + (z i).val ^ 2 := by
    have heq : ((x i).val : ℤ) + (z i).val = (y i).val + ((y i).val : ℤ) := by exact_mod_cast h i
    have hh : ((y i).val : ℤ)^2 + ((y i).val : ℤ)^2 ≤
        ((x i).val : ℤ)^2 + ((z i).val : ℤ)^2 := by
      nlinarith [sq_nonneg (((x i).val : ℤ) - (z i).val), congrArg (fun t : ℤ => t^2) heq]
    exact_mod_cast hh
  funext i
  apply Fin.ext
  by_contra hne
  have hlt : (∑ j, ((y j).val ^ 2 + (y j).val ^ 2)) <
      ∑ j, ((x j).val ^ 2 + (z j).val ^ 2) := by
    refine Finset.sum_lt_sum (fun j _ => bound j) ⟨i,Finset.mem_univ _,?_⟩
    have heq : ((x i).val : ℤ) + (z i).val = (y i).val + ((y i).val : ℤ) := by exact_mod_cast h i
    have hn : ((x i).val : ℤ) ≠ (z i).val := by omega
    have hh : ((y i).val : ℤ)^2 + ((y i).val : ℤ)^2 <
        ((x i).val : ℤ)^2 + ((z i).val : ℤ)^2 := by
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn), congrArg (fun t : ℤ => t^2) heq]
    exact_mod_cast hh
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hlt
  change energy y + energy y < energy x + energy z at hlt
  rw [hxy,hzy] at hlt
  exact (lt_irrefl _) hlt

theorem layerMatching (d : ℕ) :
    ∃ m : ℕ, TriangleMatching (4 * (2*d)^d) (2 * (2*d)^d * m) ∧
      d^d ≤ (1 + d * (d-1)^2) * m := by
  classical
  let layers := Finset.range (1 + d * (d-1)^2)
  let fiber := fun k : ℕ => Finset.univ.filter (fun x : Fin d → Fin d => energy x = k)
  have inside (x : Fin d → Fin d) : energy x ∈ layers := by
    have h : energy x ≤ ∑ _ : Fin d, (d-1)^2 := by
      exact Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (by have := (x i).isLt; omega) _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    exact Finset.mem_range.mpr (by omega)
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image layers (fun j => (fiber j).card)
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  have count : d^d = ∑ j ∈ layers, (fiber j).card := by
    simp only [fiber, Finset.card_filter]
    rw [Finset.sum_comm]
    simp [inside]
  have inj : Function.Injective (@encode d) := by
    intro x y e
    have h := noCarry d d (fun i => (x i).val) (fun i => (y i).val) (fun i => (x i).val)
      (fun i => (x i).isLt) (fun i => (y i).isLt) (fun i => (x i).isLt)
      (show encode x + encode x = encode y + encode y by rw [e])
    funext i
    apply Fin.ext
    have := h i
    omega
  let F := (fiber k).image encode
  have sub : F ⊆ Finset.range ((2*d)^d) := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (code_lt d d _ (fun i => (x i).isLt))
  have free : ThreeAPFree (F : Set ℕ) := by
    intro a ha b hb c hc e
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
    exact congrArg encode (strictLayer x y z
      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
      ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hy).2.symm) e)
  refine ⟨F.card,triangle_matching_of_free sub free,?_⟩
  rw [count, show F.card = (fiber k).card from Finset.card_image_of_injective _ inj]
  exact (Finset.sum_le_sum hmax).trans (by simp [layers])

theorem layerPrice {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
    {Δ : Set (ℝ × ℝ) → ℝ} (G : Scalar.WholePlane 𝕜 Δ) (diag : G.diagonals)
    {a b x : ℝ × ℝ} (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hp : 0 < Δ {a,b,x}) (d : ℕ) (hd : 0 < d) :
    ∃ m : ℕ, 0 < m ∧ d^d ≤ (1 + d * (d-1)^2) * m ∧
      Real.log (↑(2 * (2*d)^d * m : ℕ)) * Δ {a,b,x} ≤
        Real.log (↑(4 * (2*d)^d : ℕ)) * (Δ {a,b} + Δ {a,x} + Δ {b,x}) := by
  obtain ⟨m,matchings,hsize⟩ := layerMatching d
  have hm : 0 < m := by
    by_contra! hn
    have hzero : m = 0 := by omega
    rw [hzero,mul_zero] at hsize
    exact (not_lt_of_ge hsize) (pow_pos hd d)
  exact ⟨m,hm,hsize,Scalar.triangle_compare G diag hab hax hbx hp
    (4 * (2*d)^d) (2 * (2*d)^d * m) (by positivity) (by positivity) matchings⟩

end Q484.Perimeter.Digits1513
