import Q484.HeightGrid.MarkDyadic
namespace Q484.HeightGrid
open NumberField IsDedekindDomain Q484.Division Q484.Smooth
variable {F Base X Y Z : Type} [Field F] [NumberField F] [Field Base] [NumberField Base] [Algebra Base F]

theorem chosen_rational_local (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {bits len : ℕ} {b M : ℝ} (T : Finset ℕ) (w : Z → ℕ → F) (c : Z → Matrix X X F)
    (input : Matrix X Y F) (out : Matrix Y X F)
    (hw : ∀ t j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (w t j))
    (hc : ∀ t i j, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2) (c t i j))
    (hi : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (input i j))
    (ho : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (out i j))
    (h₁ : (if p = 2 then (bits:ℝ) else 0) ≤ b)
    (h₂ : (if p = 2 then (bits:ℝ)*2 else 0) ≤ b+M*((len:ℝ)+1)) :
    (∀ v t j, j ∈ T → ‖algebraMap F (receiveField F p place v) (w t j)‖ ≤ (2:ℝ)^b) ∧
    (∀ v t i j, ‖algebraMap F (receiveField F p place v) (c t i j)‖ ≤ (2:ℝ)^b*((2:ℝ)^M)^(len+1)) ∧
    (∀ v i j, ‖algebraMap F (receiveField F p place v) (input i j)‖ ≤ (2:ℝ)^b*((2:ℝ)^M)^(len+1)) ∧
    (∀ v i j, ‖algebraMap F (receiveField F p place v) (out i j)‖ ≤ (2:ℝ)^b*((2:ℝ)^M)^(len+1)) := by
  have bound (v : ↥(primesOverFinset place (𝓞 F))) {x : F} {k : ℕ} {a : ℝ}
      (h : IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^k) x)
      (ha : (if p = 2 then (bits:ℝ)*k else 0) ≤ a) :
      ‖algebraMap F (receiveField F p place v) x‖ ≤ (2:ℝ)^a := by
    apply (receive_dyadic p place v h).trans
    split_ifs at ha ⊢ with he
    · rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      simpa using ha
    · rw [one_pow]
      exact Real.one_le_rpow (by norm_num) ha
  have h₃ : (if p = 2 then (bits:ℝ) else 0) ≤ b+M*((len:ℝ)+1) := by
    refine le_trans ?_ h₂
    split <;> linarith [Nat.cast_nonneg (α:=ℝ) bits]
  have eq : (2:ℝ)^b*((2:ℝ)^M)^(len+1) = (2:ℝ)^(b+M*((len:ℝ)+1)) := by
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2), ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    simp
  simp only [eq]
  exact ⟨fun v t j _ => bound v (k:=1) (by simpa using hw t j) (by simpa using h₁),
    fun v t i j => bound v (hc t i j) (by simpa using h₂),
    fun v i j => bound v (k:=1) (by simpa using hi i j) (by simpa using h₃),
    fun v i j => bound v (k:=1) (by simpa using ho i j) (by simpa using h₃)⟩
#print axioms chosen_rational_local
end Q484.HeightGrid
