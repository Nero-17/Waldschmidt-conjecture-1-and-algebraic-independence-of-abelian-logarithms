import Q484.HeightFull.ChosenOddApproxBudget
import Q484.Local.FiniteRows
import Q484.Local.CorrectedFiniteMatrix
import Q484.Local.GroupFactorial
import Q484.Local.SumGridHeight
import Q484.Local.GroupedHeight

namespace Q484.Local

variable {K D : Type*} [Field K] [CharZero K] [DecidableEq D] [Fintype D]
  {s c : ℕ}

theorem odd_finiteRows (ℓ : ℕ) (v : AbsoluteValue K ℝ)
    (ultra : ∀ x y, v (x + y) ≤ max (v x) (v y))
    (integral : ∀ z : ℤ, v (z : K) ≤ 1)
    (S : Finset (Fin s)) (hc : S.card ≤ c) (V : Matrix (Fin c) (Fin s) K)
    (A : Matrix (Fin s × D) (Fin s × D) K)
    (block : ∀ i j : Fin s × D, i.1 ≠ j.1 → A i j = 0)
    (B : ℕ) (b M : ℝ) (hM : 0 < M)
    (hv : ∀ h j, v (rowLagrange (rowNode K) S c h j - V h j) ≤
      (v ((ℓ : K)^B))⁻¹ / M)
    (hm : ∀ i a d, v (A (i,a) (i,d)) ≤ M)
    (hb : ∀ i ∉ S, ∀ a d, v (A (i,a) (i,d)) ≤ (2 : ℝ) ^ b)
    (i j : Fin s) (a d : D) :
    v ((A * (1 - rowTensor D (rowVandermonde (rowNode (s := s) K) c * V)) :
      Matrix (Fin s × D) (Fin s × D) K) (i,a) (j,d)) ≤
      max (v ((ℓ : K)^B))⁻¹ ((2 : ℝ) ^ b * (v ((s.factorial : K) ^ c))⁻¹) := by
  have hf : (s.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
  have hy : 1 ≤ (v ((s.factorial : K) ^ c))⁻¹ := by
    rw [← one_div, le_div_iff₀ (v.pos (pow_ne_zero c hf)), one_mul]
    simpa using integral ((s.factorial : ℤ) ^ c)
  let _ := v.toNormedField
  exact finite_correction_bound ultra (rowNode K) rowNode_injective S hc V A block
    _ ((2 : ℝ) ^ b) M (v ((ℓ : K)^B))⁻¹ hy (by positivity) hM
    (inv_nonneg.mpr (v.nonneg _)) (finiteVandermonde v integral)
    (fun h k => rowLagrange_finite_bound S c hc h k v integral)
    hv hm hb i j a d

end Q484.Local


namespace Q484.Local
open NumberField MvPolynomial

variable {F I D W S T : Type*} [Field F] [NumberField F] [Fintype I]
  [Fintype D] [DecidableEq D] {t c : ℕ}

/-- A common approximant V acts on every frequency and receiving place.
The exceptional rows depend only on the estimating place l. -/
theorem odd_corrected_finite_matrix (ℓ : ℕ) (e : W → I ≃ Fin t × D)
    (V : Matrix (Fin c) (Fin t) F) (shift : W → S → Matrix I I (MvPolynomial T F))
    (bad : FinitePlace F → Finset (Fin t)) (b M : FinitePlace F → ℝ)
    (B : ℕ) (hm : ∀ l, 0 < M l) (hc : ∀ l, (bad l).card ≤ c)
    (hv : ∀ (l : FinitePlace F) h j, l (rowLagrange (rowNode F) (bad l) c h j - V h j) ≤
      (l ((ℓ : F)^B))⁻¹ / M l) :
    let A := fun (w : W) (u : S) (d : T →₀ ℕ) =>
      ((shift w u).map (fun q => q.coeff d)).submatrix (e w).symm (e w).symm
    (∀ w u d (i j : Fin t × D), i.1 ≠ j.1 → A w u d i j = 0) →
    (∀ (l : FinitePlace F) w u d i k n, l (A w u d (i,k) (i,n)) ≤ M l) →
    (∀ (l : FinitePlace F) w u d i, i ∉ bad l → ∀ k n,
      l (A w u d (i,k) (i,n)) ≤ (2 : ℝ) ^ b l) →
    ∀ (l : FinitePlace F) w u i j (d : T →₀ ℕ),
      l (((shift w u).map (fun q => q.coeff d) *
        reindexedCorrection (e w) V : Matrix I I F) i j) ≤
        max (l ((ℓ : F)^B))⁻¹ ((2 : ℝ) ^ b l * (l ((t.factorial : F) ^ c))⁻¹) := by
  intro A block hfull hreg l w u i j d
  have hna : IsNonarchimedean l := fun x y => map_add_le_max l x y
  have hi : ∀ z : ℤ, l (z : F) ≤ 1 := by
    intro z
    exact hna.apply_intCast_le_one (by simp) (map_one l) (fun a => l.val.map_neg a)
  rw [reindexedCorrection_mul]
  exact odd_finiteRows ℓ l.val hna hi (bad l) (hc l) V (A w u d) (block w u d)
    B (b l) (M l) (hm l) (hv l) (hfull l w u d) (hreg l w u d)
    (e w i).1 (e w j).1 (e w i).2 (e w j).2

end Q484.Local




namespace Q484.Local
open NumberField MvPolynomial

variable {F : Type*} [Field F] [NumberField F] {t N : ℕ}

theorem odd_finite_group_bound (ℓ : ℕ) (l : FinitePlace F) (ht : t ≤ N) (B c : ℕ) (b : ℝ) :
    max (l ((ℓ : F)^B))⁻¹ ((2 : ℝ) ^ b * (l ((t.factorial : F) ^ c))⁻¹) ≤
    max (l ((ℓ : F)^B))⁻¹ ((2 : ℝ) ^ b * (l ((N.factorial : F) ^ c))⁻¹) :=
  max_le_max le_rfl (mul_le_mul_of_nonneg_left (finite_factorial_inv_le l ht c) (by positivity))

variable {I D W S T : Type*} [Fintype I]
  [Fintype D] [DecidableEq D] {c : ℕ}

/-- A common approximant V acts on every frequency and receiving place.
The exceptional rows depend only on the estimating place l. -/
theorem odd_corrected_finite_matrix_uniform (ℓ : ℕ) (ht : t ≤ N) (e : W → I ≃ Fin t × D)
    (V : Matrix (Fin c) (Fin t) F) (shift : W → S → Matrix I I (MvPolynomial T F))
    (bad : FinitePlace F → Finset (Fin t)) (b M : FinitePlace F → ℝ)
    (B : ℕ) (hm : ∀ l, 0 < M l) (hc : ∀ l, (bad l).card ≤ c)
    (hv : ∀ (l : FinitePlace F) h j, l (rowLagrange (rowNode F) (bad l) c h j - V h j) ≤
      (l ((ℓ : F)^B))⁻¹ / M l) :
    let A := fun (w : W) (u : S) (d : T →₀ ℕ) =>
      ((shift w u).map (fun q => q.coeff d)).submatrix (e w).symm (e w).symm
    (∀ w u d (i j : Fin t × D), i.1 ≠ j.1 → A w u d i j = 0) →
    (∀ (l : FinitePlace F) w u d i k n, l (A w u d (i,k) (i,n)) ≤ M l) →
    (∀ (l : FinitePlace F) w u d i, i ∉ bad l → ∀ k n,
      l (A w u d (i,k) (i,n)) ≤ (2 : ℝ) ^ b l) →
    ∀ (l : FinitePlace F) w u i j (d : T →₀ ℕ),
      l (((shift w u).map (fun q => q.coeff d) *
        reindexedCorrection (e w) V : Matrix I I F) i j) ≤
        max (l ((ℓ : F)^B))⁻¹ ((2 : ℝ) ^ b l * (l ((N.factorial : F) ^ c))⁻¹) := by
  intro A block hfull hreg l w u i j d
  exact (odd_corrected_finite_matrix ℓ e V shift bad b M B hm hc hv block hfull hreg
    l w u i j d).trans (odd_finite_group_bound ℓ l ht B c (b l))

end Q484.Local




namespace Q484.Local
open NumberField MvPolynomial

theorem odd_sumGrid_height (ℓ : ℕ) {F G I V D W : Type*} [Field F] [NumberField F]
    [DecidableEq G] [Fintype G] [DecidableEq D] [Fintype D] [Fintype I]
    {t : G → ℕ} {c : ℕ} (idx : I ≃ Σ g, Fin (t g) × D)
    (U : ∀ g, Matrix (Fin c) (Fin (t g)) F)
    (raw : W → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) (MvPolynomial V F))
    (B n : ℕ) (b : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ)
    (X Y : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    let corr := fun g => reindexedCorrection (Equiv.refl (Fin (t g) × D)) (U g)
    (∀ (l : FinitePlace F) (u : W) g i j (d : V →₀ ℕ),
      l (((raw u g).map (fun q => q.coeff d) * corr g) i j) ≤
        max (l ((ℓ : F)^B))⁻¹ ((2 : ℝ) ^ b l * (l ((n.factorial : F) ^ c))⁻¹)) →
    (∀ (l : InfinitePlace F) (u : W) g i j (d : V →₀ ℕ),
      ‖l.embedding (((raw u g).map (fun q => q.coeff d) * corr g) i j)‖ ≤
        (2 : ℝ) ^ a l + c * (X * ((2 : ℝ) ^ a l * Y + 1))) →
    (∀ (l : FinitePlace F) (u : W) i j (d : V →₀ ℕ),
      l (((sumGrid idx (raw u)).map (fun q => q.coeff d) * sumGrid idx corr) i j) ≤
        max (l ((ℓ : F)^B))⁻¹ ((2 : ℝ) ^ b l * (l ((n.factorial : F) ^ c))⁻¹)) ∧
    (∀ (l : InfinitePlace F) (u : W) i j (d : V →₀ ℕ),
      ‖l.embedding (((sumGrid idx (raw u)).map (fun q => q.coeff d) * sumGrid idx corr) i j)‖ ≤
        (2 : ℝ) ^ a l + c * (X * ((2 : ℝ) ^ a l * Y + 1))) := by
  intro corr hfin hinf
  constructor
  · intro l u i j d
    rw [sumGrid_coeff, sumGrid_mul]
    refine sumGrid_entry idx _ (fun z => l z ≤
      max (l ((ℓ : F)^B))⁻¹ ((2 : ℝ) ^ b l * (l ((n.factorial : F) ^ c))⁻¹))
      ?_ (fun g k r => hfin l u g k r d) i j
    rw [map_zero]
    exact le_trans (inv_nonneg.mpr (NonnegHomClass.apply_nonneg l _)) (le_max_left _ _)
  · intro l u i j d
    rw [sumGrid_coeff, sumGrid_mul]
    refine sumGrid_entry idx _ (fun z => ‖l.embedding z‖ ≤
      (2 : ℝ) ^ a l + c * (X * ((2 : ℝ) ^ a l * Y + 1)))
      ?_ (fun g k r => hinf l u g k r d) i j
    rw [map_zero, norm_zero]
    positivity

end Q484.Local



namespace Q484.Local
open NumberField MvPolynomial

theorem odd_grouped_height (ℓ : ℕ) {F G I V D W : Type*} [Field F] [NumberField F]
    [DecidableEq G] [Fintype G] [DecidableEq D] [Fintype D] [Fintype I]
    {t : G → ℕ} {c : ℕ} (idx : I ≃ Σ g, Fin (t g) × D)
    (U : ∀ g, Matrix (Fin c) (Fin (t g)) F)
    (raw : W → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) (MvPolynomial V F))
    (B n : ℕ) (b : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ)
    (X Y : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (ht : ∀ g, t g ≤ n)
    (badFin : ∀ g, FinitePlace F → Finset (Fin (t g)))
    (badInf : ∀ g, InfinitePlace F → Finset (Fin (t g)))
    (Mfin : G → FinitePlace F → ℝ) (Minf : G → InfinitePlace F → ℝ)
    (hmfin : ∀ g l, 0 < Mfin g l) (hminf : ∀ g l, 0 < Minf g l)
    (hcfin : ∀ g l, (badFin g l).card ≤ c) (hcinf : ∀ g l, (badInf g l).card ≤ c)
    (hu : ∀ g i h, ‖rowVandermonde (rowNode (s := t g) ℂ) c i h‖ ≤ X)
    (hl : ∀ g l h j, ‖rowLagrange (rowNode ℂ) (badInf g l) c h j‖ ≤ Y)
    (hvfin : ∀ g (l : FinitePlace F) h j,
      l (rowLagrange (rowNode F) (badFin g l) c h j - U g h j) ≤
        (l ((ℓ : F)^B))⁻¹ / Mfin g l)
    (hvinf : ∀ g (l : InfinitePlace F) h j,
      ‖rowLagrange (rowNode ℂ) (badInf g l) c h j - l.embedding (U g h j)‖ ≤ (Minf g l)⁻¹)
    (block : ∀ g u (i j : Fin (t g) × D), i.1 ≠ j.1 → raw u g i j = 0)
    (full : ∀ g (l : FinitePlace F) u d i k r, l ((raw u g (i,k) (i,r)).coeff d) ≤ Mfin g l)
    (reg : ∀ g (l : FinitePlace F) u d i, i ∉ badFin g l → ∀ k r,
      l ((raw u g (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ b l)
    (full' : ∀ g (l : InfinitePlace F) u d i k r,
      ‖l.embedding ((raw u g (i,k) (i,r)).coeff d)‖ ≤ Minf g l)
    (reg' : ∀ g (l : InfinitePlace F) u d i, i ∉ badInf g l → ∀ k r,
      ‖l.embedding ((raw u g (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ) ^ a l) :
    let corr := fun g => reindexedCorrection (Equiv.refl (Fin (t g) × D)) (U g)
    (∀ (l : FinitePlace F) (u : W) i j (d : V →₀ ℕ),
      l (((sumGrid idx (raw u)).map (fun q => q.coeff d) * sumGrid idx corr) i j) ≤
        max (l ((ℓ : F)^B))⁻¹ ((2 : ℝ) ^ b l * (l ((n.factorial : F) ^ c))⁻¹)) ∧
    (∀ (l : InfinitePlace F) (u : W) i j (d : V →₀ ℕ),
      ‖l.embedding (((sumGrid idx (raw u)).map (fun q => q.coeff d) * sumGrid idx corr) i j)‖ ≤
        (2 : ℝ) ^ a l + c * (X * ((2 : ℝ) ^ a l * Y + 1))) := by
  have hblock (g : G) (u : W) (d : V →₀ ℕ) (i j : Fin (t g) × D) (h : i.1 ≠ j.1) :
      (raw u g i j).coeff d = 0 := by simp [block g u i j h]
  refine odd_sumGrid_height ℓ idx U raw B n b a X Y hx hy ?_ ?_
  · intro l u g i j d
    exact odd_corrected_finite_matrix_uniform ℓ (ht g) (fun _ : Unit => Equiv.refl (Fin (t g) × D))
      (U g) (fun _ w => raw w g) (badFin g) b (Mfin g) B (hmfin g) (hcfin g) (hvfin g)
      (fun _ => hblock g) (fun v _ => full g v) (fun v _ => reg g v) l () u i j d
  · intro l u g i j d
    exact corrected_arch_matrix (fun _ : Unit => Equiv.refl (Fin (t g) × D))
      (U g) (fun _ w => raw w g) (badInf g) a (Minf g) X Y hx hy (hminf g) (hcinf g)
      (hu g) (hl g) (hvinf g) (fun _ => hblock g) (fun v _ => full' g v)
      (fun v _ => reg' g v) l () u i j d

end Q484.Local

