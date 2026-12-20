import Q484.SignedFull.DirectRegActualPlain

namespace Q484.Signed.Direct

theorem gridLocalBounds {F K T X Y : Type} [Field F] [NormedField K]
    [Fintype T] [Fintype X] [Fintype Y]
    (σ : F →+* K) {D : ℝ} (hp : 0 < D) (indices : Finset ℕ)
    (w : T → ℕ → F) (c : T → Matrix Y Y F)
    (out : Matrix X Y F) (input : Matrix Y X F) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ t j, j ∈ indices → ‖σ (w t j)‖ ≤ B) ∧
      (∀ t i j, ‖σ (c t i j)‖ ≤ B * D) ∧ 1 ≤ B * D ∧
      (∀ i j, ‖σ (out i j)‖ ≤ B * D) ∧ (∀ i j, ‖σ (input i j)‖ ≤ B * D) := by
  classical
  have bounded {A : Type} [Fintype A] (f : A → ℝ) : ∃ b, ∀ a, f a ≤ b := by
    obtain ⟨b,hb⟩ := (Set.finite_range f).bddAbove
    exact ⟨b,fun a => hb (Set.mem_range_self a)⟩
  obtain ⟨a,ha⟩ := bounded (fun z : T × ↥indices => ‖σ (w z.1 z.2)‖)
  obtain ⟨b,hb⟩ := bounded (fun z : T × Y × Y => ‖σ (c z.1 z.2.1 z.2.2)‖)
  obtain ⟨e,he⟩ := bounded (fun z : X × Y => ‖σ (out z.1 z.2)‖)
  obtain ⟨f,hf⟩ := bounded (fun z : Y × X => ‖σ (input z.1 z.2)‖)
  let B := max (max 0 a) (max (max 1 b) (max e f) / D)
  have h : max (max 1 b) (max e f) ≤ B * D := (div_le_iff₀ hp).mp (le_max_right _ _)
  have h₁ := (le_max_left _ _).trans h
  have h₂ := (le_max_right _ _).trans h
  exact ⟨B,(le_max_left _ _).trans (le_max_left _ _),
    fun t j hj => (ha (t,⟨j,hj⟩)).trans ((le_max_right _ _).trans (le_max_left _ _)),
    fun t i j => (hb (t,i,j)).trans ((le_max_right _ _).trans h₁),
    (le_max_left _ _).trans h₁,fun i j => (he (i,j)).trans ((le_max_left _ _).trans h₂),
    fun i j => (hf (i,j)).trans ((le_max_right _ _).trans h₂)⟩

end Q484.Signed.Direct
