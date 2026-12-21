import Q484.Signed.CyclotomicLayer
namespace Q484.Signed
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ₀" => (Ω ≃ₐ[ℚ] Ω)

theorem katoBaseRoot23 (p : ℕ) [Fact p.Prime] (g : Γ₀)
    (x : Ω) (hx : x ^ p = 1) : (g ^ (p-1)) x = x := by
  have hp := (Fact.out : p.Prime).pos
  lift x to Ωˣ using IsUnit.of_pow_eq_one hx hp.ne'
  let ζ : rootsOfUnity p Ω := ⟨x,(mem_rootsOfUnity' p x).mpr hx⟩
  obtain ⟨a,ha⟩ := map_rootsOfUnity_eq_pow_self g ζ
  change g (x : Ω) = (x : Ω)^a at ha
  have it (n : ℕ) : (g ^ n) (x : Ω) = (x : Ω) ^ (a ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' g]
      change g ((g ^ n) (x : Ω)) = _
      rw [ih, map_pow, ha, ← pow_mul, pow_succ' a]
  have red (n : ℕ) : (x : Ω) ^ n = (x : Ω) ^ (n % p) := by
    calc
      _ = (x : Ω) ^ (n % p + p * (n / p)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, hx, one_pow, mul_one]
  have he : a ^ p % p = a % p := by
    have h : ((a ^ p : ℕ) : ZMod p) = (a : ZMod p) := by
      rw [Nat.cast_pow, ZMod.pow_card]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val h
  apply g.injective
  change (g * g ^ (p-1)) (x : Ω) = g (x : Ω)
  rw [← pow_succ', Nat.sub_add_cancel hp, it, ha, red (a ^ p), he, ← red a]

theorem katoLayerPower23 (p : ℕ) [Fact p.Prime] (g : Γ₀) (n : ℕ) :
    g ^ (p ^ n) ∈ cyclotomicLayer p n := by
  induction n with
  | zero =>
    intro x hx
    simpa using katoBaseRoot23 p g x (by simpa using hx)
  | succ n ih =>
    intro x hx
    let σ := (g ^ (p ^ n)) ^ (p-1)
    have fixed (y : Ω) (hy : y ^ p = 1) : σ y = y := katoBaseRoot23 p _ _ hy
    have h : σ (x ^ p) = x ^ p := by
      apply ih
      rw [← pow_mul, ← pow_succ']
      exact hx
    have hp := (Fact.out : p.Prime).pos
    have nx : x ≠ 0 := fun hz => by
      rw [hz, zero_pow (pow_pos hp _).ne'] at hx
      exact zero_ne_one hx
    have hu : (σ x / x) ^ p = 1 := by
      rw [div_pow, ← map_pow, h, div_self (pow_ne_zero _ nx)]
    have iter (k : ℕ) : (σ ^ k) x = (σ x / x) ^ k * x := by
      induction k with
      | zero => simp
      | succ k hk =>
        rw [pow_succ' σ]
        change σ ((σ ^ k) x) = _
        rw [hk, map_mul, map_pow, fixed _ hu, pow_succ, mul_assoc, div_mul_cancel₀ _ nx]
    change ((g ^ (p ^ (n+1))) ^ (p-1)) x = x
    rw [pow_succ p, pow_mul g, ← pow_mul, mul_comm p (p-1), pow_mul]
    exact (iter p).trans (by rw [hu, one_mul])

theorem katoOnto23 (p : ℕ) [Fact p.Prime] {Δ : Type*} [Group Δ] [Fintype Δ]
    (χ : Γ₀ →* Δ) (surj : Function.Surjective χ) (order : Fintype.card Δ = p-1)
    (n : ℕ) : Function.Surjective (χ.comp (cyclotomicLayer p n).subtype) := by
  intro x
  obtain ⟨g,rfl⟩ := surj x
  refine ⟨⟨g ^ (p ^ n), katoLayerPower23 p g n⟩, ?_⟩
  change χ (g ^ (p ^ n)) = χ g
  rw [map_pow]
  have fixed : (χ g) ^ p = χ g := by
    have h : (χ g) ^ Fintype.card Δ = 1 := pow_card_eq_one
    rw [order] at h
    calc
      _ = (χ g) ^ (p-1+1) := by rw [Nat.sub_add_cancel (Fact.out : p.Prime).pos]
      _ = _ := by rw [pow_succ, h, one_mul]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ p, pow_mul, ih, fixed]

#print axioms katoOnto23
end Q484.Signed
