import Q484.HeightFull.MarkedArchBad
namespace Q484.HeightFull
open Q484.Crystal Q484.Height Q484.Height.MarkedProjection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
local notation "Rows" => (Fin d → ZMod N)
local notation "J" => (I ⊕ (Bool × Fin 2))
local notation "A" => (ZMod N × ZMod N)
variable {T B : Type} [AddCommGroup T] [AddCommGroup B]

def archAway (π : ℂ →+ T) (emb : B →+ T) (r : ℝ) (b : B) : Prop :=
  ∀ z, π z = emb b → r ≤ ‖z‖

theorem archAway.ne {π : ℂ →+ T} {emb : B →+ T} {r : ℝ} {b : B}
    (h : archAway π emb r b) (hr : 0 < r) : b ≠ 0 := by
  rintro rfl
  have := h 0 (by simp)
  simp at this
  exact hr.not_ge this

theorem markedArchAvoid {K : J → Type} [∀ j, Fintype (K j)]
    (π : ℂ →+ T) (emb : B →+ T) (pts : Rows → J → B)
    (D : ∀ j, K j → B) (q : ∀ j, K j → ℂ) (hq : ∀ j k, π (q j k) = emb (D j k))
    (ω₁ ω₂ : ℂ)
    (ker : ∀ z, π z = 0 → ∃ k l : ℤ, z = (k:ℝ) • ω₁ + (l:ℝ) • ω₂)
    (u v : ℂ →L[ℝ] ℝ) (hu : u ω₁ = 1) (hu' : u ω₂ = 0)
    (hv : v ω₁ = 0) (hv' : v ω₂ = 1)
    {C ε δ : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (cu : ‖u‖ ≤ C) (cv : ‖v‖ ≤ C)
    (hd : δ ≤ 1) (hsmall : 16*C*ε*N ≤ 1)
    (hN : Fintype.card (Option (Bool × (Σ j, K j)))*Fintype.card J ≤ N)
    (digits : ∀ x : Rows, ∃ (shift : J → ℂ) (perm : J → Equiv.Perm A),
      ∀ (a : J → A) j, let z := perm j (orbitShiftPair e j (x+orbitShiftRow e a))
      π (shift j + ((z.1.val:ℝ)/N) • ω₁ + ((z.2.val:ℝ)/N) • ω₂) = emb (pts (x+orbitShiftRow e a) j)) :
    ∃ bad : Finset Rows, (∀ x, (univ.filter fun a : J → A => x + orbitShiftRow e a ∈ bad).card *
      ⌊(N:ℝ)^δ⌋₊ ≤ Fintype.card (J → A)) ∧
    ∀ y ∉ bad, Good (pts y) D ∧ ∀ j, archAway π emb ε (pts y j) ∧
      ∀ k, archAway π emb ε (pts y j + D j k) ∧ archAway π emb ε (pts y j - D j k) := by
  let pole : J → Option (Bool × (Σ j, K j)) → ℂ := fun _ p =>
    match p with
    | none => 0
    | some (b,⟨i,k⟩) => if b then q i k else -q i k
  obtain ⟨bad,count,safe⟩ := markedArchBad e π (fun y j => emb (pts y j)) pole ω₁ ω₂ ker u v
    hu hu' hv hv' hC hε.le cu cv hd hsmall hN digits
  refine ⟨bad,count,?_⟩
  intro y hy
  have avoid (j : J) (p : Option (Bool × (Σ j, K j))) (b : B)
      (hb : emb b + π (pole j p) = emb (pts y j)) : archAway π emb ε b := by
    intro z hz
    have ht := safe y hy j (z + pole j p) (by rw [map_add,hz,hb]) p
    rw [dist_eq_norm,add_sub_cancel_right] at ht
    linarith
  have orig (j : J) := avoid j none (pts y j) (by simp [pole])
  have plus (j : J) (k : K j) := avoid j (some (false,⟨j,k⟩)) (pts y j + D j k)
    (by simp [pole,hq])
  have minus (j : J) (k : K j) := avoid j (some (true,⟨j,k⟩)) (pts y j - D j k)
    (by simp [pole,hq])
  refine ⟨?_,fun j => ⟨orig j,fun k => ⟨plus j k,minus j k⟩⟩⟩
  intro j
  exact ⟨(orig j).ne hε,fun k => ⟨fun h => (minus j k).ne hε (sub_eq_zero.mpr h),
    fun h => (plus j k).ne hε (add_eq_zero_iff_eq_neg.mpr h)⟩⟩
#print axioms markedArchAvoid
end
end Q484.HeightFull
