import Q484.MovingCompare.OrbitBoxCosts
open Q484.Scales
noncomputable section
namespace Q484.Compression.BoxInputs
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Kronecker Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3100000
set_option maxRecDepth 8192

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

theorem actualMatrixGrowth (P₀ : ℕ) (Pwide : ℝ) (hwide : (P₀:ℝ) ≤ Pwide) (c : ℝ) (hc : 0 ≤ c) (hm : 0 < P₀) (hR : 8 ≤ smoothR P₀) (B : ℕ) (P : ℝ) (hP : 0 ≤ P)
    (hoff : ∀ ξ l i w a, (u.x ξ l i w a).natAbs ≤ B)
    (hp : ∀ w a i, i ∈ fullᶜ → ‖u.proper w a i‖ ≤ P)
    (hs : ∀ w a p, (u.scalar w a p).re = 0)
    (hD : (Fintype.card D : ℝ) ≤ (2 : ℝ) ^ (smoothR P₀ ^ c))
    (hW : (Fintype.card W : ℝ) ≤ (2 : ℝ) ^ ((P₀ : ℝ) * smoothR P₀ ^ c))
    (hκ : (Fintype.card κ : ℝ) ≤ (2 : ℝ) ^ (smoothR P₀ ^ c))
    (hB : ((B : ℕ) : ℝ) ≤ (2 : ℝ) ^ (smoothR P₀ ^ c))
    (hN : (N : ℝ) ≤ (2 : ℝ) ^ (smoothR P₀ ^ c))
    (hP' : P ≤ (2 : ℝ) ^ (smoothR P₀ ^ c))
    (hf : (full.card : ℝ) ≤ (P₀ : ℝ) * smoothR P₀ ^ c)
    (hg : ((fullᶜ).card : ℝ) ≤ (2 : ℝ) ^ (smoothR P₀ ^ c))
    (hk : (k : ℝ) ≤ smoothR P₀ ^ c)
    (hJ : (J : ℝ) ≤ (P₀ : ℝ) * smoothR P₀ ^ c)
    (hleft : ∀ ξ L, u.letter ξ = .inl L → ∀ i j, ‖L i j‖ ≤ (2 : ℝ) ^ (Pwide * smoothR P₀ ^ (3*c+1))) :
    ∀ j a i l, ‖u.M j a i l‖ ≤ (2 : ℝ) ^ (Pwide * smoothR P₀ ^ (3*c+1)) := by
  intro j a i l
  rcases h : u.letter j with L | r
  · exact u.M_inl_bound j L h _ (hleft j L h) a i l
  refine (u.M_bound B P hP hoff hp hs j r h a i l).trans ?_
  refine le_trans (b := (2:ℝ)^((P₀:ℝ)*smoothR P₀^(3*c+1))) ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hwide (Real.rpow_nonneg (smoothR_pos _).le _)))
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  simp only [Nat.cast_mul, Nat.cast_pow]
  let t := smoothR P₀ ^ c
  have ht : 1 ≤ t := Real.one_le_rpow (by linarith) hc
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hm₁ : (1 : ℝ) ≤ P₀ := by exact_mod_cast (show 1 ≤ P₀ from hm)
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have hbase : max 1 (((fullᶜ).card : ℝ) * ((Fintype.card κ : ℝ) *
      ((B : ℝ) * P))) ≤ (2 : ℝ) ^ (t + (t + (t+t))) := by
    refine max_le (Real.one_le_rpow (by norm_num) (by positivity)) ?_
    rw [Real.rpow_add h₂, Real.rpow_add h₂, Real.rpow_add h₂]
    gcongr
  calc
    _ ≤ ((2 : ℝ)^t)^full.card * (2^((P₀:ℝ)*t) * (2^t)^k) *
        ((2 : ℝ)^(t + (t + (t+t))))^J := by gcongr
    _ = (2 : ℝ)^(t * full.card + ((P₀:ℝ)*t + t*k) + (t + (t + (t+t))) * J) := by
      simp only [Real.rpow_add h₂, Real.rpow_mul_natCast h₂.le]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      calc
        _ ≤ t * ((P₀:ℝ)*t) + ((P₀:ℝ)*t + t*t) + (t + (t + (t+t))) * ((P₀:ℝ)*t) := by
          gcongr
        _ ≤ (P₀:ℝ)*t^3*8 := by
          have h₁ := mul_le_mul_of_nonneg_right ht (show 0 ≤ (P₀:ℝ)*t by positivity)
          have h₂' := mul_le_mul_of_nonneg_right ht (show 0 ≤ (P₀:ℝ)*t^2 by positivity)
          have h₃ := mul_le_mul_of_nonneg_right hm₁ (show 0 ≤ t^2 by positivity)
          linarith [show 0 ≤ (P₀:ℝ)*t^3 by positivity]
        _ ≤ (P₀:ℝ)*t^3*smoothR P₀ := by gcongr
        _ = _ := by
          rw [Real.rpow_add (smoothR_pos P₀), Real.rpow_one, mul_comm (3 : ℝ) c,
            show (3 : ℝ) = (↑(3 : ℕ) : ℝ) by norm_num,
            Real.rpow_mul_natCast (smoothR_pos P₀).le]
          exact mul_assoc _ _ _

end Q484.Compression.BoxInputs
namespace Q484.Upper
open Q484.Compression Q484.Smooth Q484.Tensor Q484.Readout Q484.Scales Filter
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem actualMatrixScaled {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ)
    {n₀ : ℕ} (hw : 0 < n₀) {η : ℝ} (hη : 0 < η) (C c z : ℝ) (hz : 0 ≤ z) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let A := auxU k (m i)
      ∀ (σ Ξ X D₀ κ W : Type) [Fintype σ] [DecidableEq σ]
        (g m₀ J d₀ N : ℕ) (full : Finset σ) (q : Fin n₀ → ℕ)
        [Fintype X] [DecidableEq X] [Fintype D₀] [DecidableEq D₀]
        [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
        [∀ j, NeZero (N * q j)] (u : BoxInputs Ξ X D₀ κ W g m₀ J d₀ N full q)
        (U : Fin k → ℕ) (V : ↥full → Fin n₀ → ℕ)
        (a : ℝ) {b : ℕ} (v : Fin n₀ → Fin b → ℤ),
        (∀ l s r w e, (u.x l s r w e).natAbs ≤ ∏ t, U t) →
        (∀ w e j t, (u.Δ w e j t).natAbs ≤ V j t) →
        N = (m i)^k → q = sideMultiplier (fun j => ‖v j‖) (D i) (a*k) η →
        (∀ t, (U t : ℝ) ≤ (m i : ℝ) * (D i : ℝ)^a * R^C) →
        (Fintype.card κ : ℝ) ≤ R^c →
        (∀ j t, (V j t : ℝ) ≤ ‖v t‖) →
        2 ≤ A → full.card ≤ A → 1 + n₀ ≤ A^500 →
        (∀ t, v t ≠ 0) → 0 ≤ a →
        (D i : ℝ)^(η + a*k*(n₀ : ℝ)) * (∏ j, ‖v j‖) ≤ (d₀ : ℝ) →
        ∀ P : ℝ, 0 ≤ P →
        (∀ w e j, j ∈ fullᶜ → ‖u.proper w e j‖ ≤ P) →
        (∀ w e p, (u.scalar w e p).re = 0) →
        (Fintype.card D₀ : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        (Fintype.card W : ℝ) ≤ (2 : ℝ) ^ ((m i : ℝ) * R ^ z) →
        (Fintype.card κ : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        ((∏ t, U t : ℕ) : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        (N : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        P ≤ (2 : ℝ) ^ (R ^ z) →
        (full.card : ℝ) ≤ (m i : ℝ) * R ^ z →
        ((fullᶜ).card : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        (g : ℝ) ≤ R ^ z →
        (J : ℝ) ≤ (m i : ℝ) * R ^ z →
        ∀ Pwide : ℝ, (m i:ℝ) ≤ Pwide →
        (∀ ξ L, u.letter ξ = .inl L → ∀ i' j, ‖L i' j‖ ≤ (2 : ℝ) ^ (Pwide * R ^ z)) →
        (∀ j a i' l, ‖u.M j a i' l‖ ≤ (2 : ℝ) ^ (Pwide * R ^ (3*z+1))) ∧
        (∀ l, u.cost l ≤ ⌊(Fintype.card X : ℝ) / R^3⌋₊) := by
  filter_upwards [paper_box_cost h k hw hη C c,
    h.m_top.eventually (eventually_gt_atTop 0),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 8)] with i hcost hm hR
  intro R A σ Ξ X D₀ κ W _ _ g m₀ J d₀ N full q _ _ _ _ _ _ _ _ _ _ u U V a b v
    hU hV hN hq hu hb hv ha hf hd hx ht budget P hP hp hs hD hW hκ hB hN' hP' hf' hg hk hJ Pwide hwide hleft
  refine ⟨u.actualMatrixGrowth (m i) Pwide hwide z hz hm hR (∏ t, U t) P hP hU hp hs hD hW hκ hB hN'
    hP' hf' hg hk hJ ?_, ?_⟩
  · intro ξ L he i' j
    refine (hleft ξ L he i' j).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ R by change 8 ≤ R at hR; linarith) (by linarith)) ((Nat.cast_nonneg _).trans hwide)
  intro l
  exact hcost σ Ξ X D₀ κ W g m₀ J d₀ N full q u l U V a v (hU l) hV hN hq hu hb hv
    ha hf hd hx ht budget

end Q484.Upper


namespace Q484.MovingCompare
open Q484.Compression Q484.Smooth Q484.Tensor Q484.Readout Q484.Scales Filter
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem actualMatrixCosts {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ)
    (dim : ℕ) {η : ℝ} (hη : 0 < η) (C c z : ℝ) (hz : 0 ≤ z) :
    ∀ᶠ i in atTop, ∀ n₀ : ℕ, 0 < n₀ → n₀ ≤ dim →
      let R := smoothR (m i)
      let A := auxU k (m i)
      ∀ (σ Ξ X D₀ κ W : Type) [Fintype σ] [DecidableEq σ]
        (g m₀ J d₀ N : ℕ) (full : Finset σ) (q : Fin n₀ → ℕ)
        [Fintype X] [DecidableEq X] [Fintype D₀] [DecidableEq D₀]
        [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
        [∀ j, NeZero (N * q j)] (u : BoxInputs Ξ X D₀ κ W g m₀ J d₀ N full q)
        (U : Fin k → ℕ) (V : ↥full → Fin n₀ → ℕ)
        (a : ℝ) {b : ℕ} (v : Fin n₀ → Fin b → ℤ),
        (∀ l s r w e, (u.x l s r w e).natAbs ≤ ∏ t, U t) →
        (∀ w e j t, (u.Δ w e j t).natAbs ≤ V j t) →
        N = (m i)^k → q = sideMultiplier (fun j => ‖v j‖) (D i) (a*k) η →
        (∀ t, (U t : ℝ) ≤ (m i : ℝ) * (D i : ℝ)^a * R^C) →
        (Fintype.card κ : ℝ) ≤ R^c →
        (∀ j t, (V j t : ℝ) ≤ ‖v t‖) →
        2 ≤ A → full.card ≤ A → 1 + n₀ ≤ A^500 →
        (∀ t, v t ≠ 0) → 0 ≤ a →
        (D i : ℝ)^(η + a*k*(n₀ : ℝ)) * (∏ j, ‖v j‖) ≤ (d₀ : ℝ) →
        ∀ P : ℝ, 0 ≤ P →
        (∀ w e j, j ∈ fullᶜ → ‖u.proper w e j‖ ≤ P) →
        (∀ w e p, (u.scalar w e p).re = 0) →
        (Fintype.card D₀ : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        (Fintype.card W : ℝ) ≤ (2 : ℝ) ^ ((m i : ℝ) * R ^ z) →
        (Fintype.card κ : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        ((∏ t, U t : ℕ) : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        (N : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        P ≤ (2 : ℝ) ^ (R ^ z) →
        (full.card : ℝ) ≤ (m i : ℝ) * R ^ z →
        ((fullᶜ).card : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        (g : ℝ) ≤ R ^ z →
        (J : ℝ) ≤ (m i : ℝ) * R ^ z →
        ∀ Pwide : ℝ, (m i:ℝ) ≤ Pwide →
        (∀ ξ L, u.letter ξ = .inl L → ∀ i' j, ‖L i' j‖ ≤ (2 : ℝ) ^ (Pwide * R ^ z)) →
        (∀ j a i' l, ‖u.M j a i' l‖ ≤ (2 : ℝ) ^ (Pwide * R ^ (3*z+1))) ∧
        (∀ l, u.cost l ≤ ⌊(Fintype.card X : ℝ) / R^3⌋₊) := by
  have hv := eventually_all.mpr (fun w : Fin dim =>
    Q484.Upper.actualMatrixScaled h k (Nat.succ_pos w.val) hη C c z hz)
  filter_upwards [hv] with i hi
  rintro (_|w) hw hd
  · omega
  exact hi ⟨w,by omega⟩

end Q484.MovingCompare

