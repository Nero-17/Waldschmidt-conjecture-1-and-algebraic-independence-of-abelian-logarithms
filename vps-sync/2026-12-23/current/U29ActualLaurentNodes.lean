import U29FixedMassDegreeApplication
import U29AssignedPolynomialRelabel
import Q484.Spectral.LaurentNodes
import Q484.Spectral.TransferOutput

namespace Q484.Unnumbered20
open Q484.Tensor Q484.Spectral Q484.Criterion Q484.Upper Q484.Scales Polynomial Filter
open scoped Classical
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private theorem u29NodeShift (f : GaussianInt →+* ℂ) (S b : ℕ) (z : ℂ) (hz : z ≠ 0)
    (q : GaussianInt[X]) :
    gaussianEval f (S+b) z q * z^S = gaussianEval f b z q := by
  simp only [gaussianEval, zpow_neg, zpow_natCast, pow_add]
  field_simp <;> ring

private theorem u29NodeSum {s d t : ℕ} {T ι : Type} [Fintype T] [Fintype ι] [DecidableEq ι]
    (b m : ℕ) (q : T → GaussianInt[X])
    (M : T → (Fin s → Fin 2) → ℕ → Matrix ι ι GaussianInt[X])
    (L : T → Matrix (EndIndex s d) ι GaussianInt[X])
    (R : T → Matrix ι (EndIndex s d) GaussianInt[X])
    (p : ChainEntries s d t → GaussianInt[X])
    (eq : ∀ y, p y = ∑ v, weightedChain (q v) (M v) (L v) (R v) y) :
    let S := t*(b+s*(b+b)+b)
    let N := S+b
    (∀ y, (p y).natDegree ≤ 2*N) →
    ∃ w : Fin (2*N+1) → ℂ,
      grouped s d t (fun y => dyadicTrunc (gaussianSupport N (p y))
        (gaussianRealCoeff N (p y)) m) =
      ∑ k : (Fin (2*N+1) × Bool) × T,
        let z := laurentNodes N k.1.1
        let f := if k.1.2 then gaussianPlus else gaussianMinus
        (w k.1.1 / 2) • (gaussianEval f b z (q k.2) •
          chainOutput (t := t) (fun bits i => (M k.2 bits i).map (gaussianEval f (2*b) z))
            ((R k.2).map (gaussianEval f b z)) ((L k.2).map (gaussianEval f b z))) := by
  intro S N hp
  obtain ⟨w,hw⟩ := gaussianInterpolate N m (laurentNodes N)
    (laurentNodes_injective N) (laurentNodes_ne_zero N)
  let V : Fin (2*N+1) × Bool → SiteTensor s d t :=
    fun k => (w k.1 / 2) • signedEvaluation p N (laurentNodes N k.1) k.2
  refine ⟨w,?_⟩
  rw [Fintype.sum_prod_type]
  trans ∑ k, V k
  · funext y
    rw [Finset.sum_apply, Fintype.sum_prod_type]
    unfold grouped
    rw [hw _ (hp _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [V, Fintype.sum_bool, Pi.smul_apply, smul_eq_mul, signedEvaluation,
      ite_true, Bool.false_eq_true, ite_false]
    ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    unfold V
    rw [funext eq, signedEvaluation_sum (fun v => weightedChain (t := t) (q v) (M v) (L v) (R v)),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hn := laurentNodes_ne_zero N k.1
    rw [weightedChain_eval (q v) (M v) (L v) (R v) N b (b+b) b _ hn k.2]
    have cancel (f : GaussianInt →+* ℂ) : gaussianEval f N (laurentNodes N k.1) (q v) *
        laurentNodes N k.1 ^ (t*(b+s*(b+b)+b)) = gaussianEval f b (laurentNodes N k.1) (q v) :=
      u29NodeShift f S b _ hn _
    simp only [cancel, two_mul b, chainOutput]
    all_goals rfl

theorem u29_actual_laurent_nodes {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k₀ : ℕ} (hk : 0 < k₀) (C₀ : ℕ) :
    ∀ᶠ j in atTop,
    let U := auxU k₀ (seq j)
    let k := (seq j)^C₀
    let b : ℕ := 2^U
    let t := U^100
    ∀ (T H I : Type) [Fintype T] [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
      (s d A ρ : ℕ), s ≤ U → d ≤ 2^U →
      Fintype.card (Fin A × (I × H)) + ρ ≤ 2^(2*U) →
      Fintype.card T ≤ 2^(U^2) →
      let State := Fin A × (I × H)
      let N := t*(b+s*(b+b)+b)+b
      let D := b+k+1
      ∀ (B : ℝ)
        (blocks : T → ℕ → Fin 2 → Fin A → Matrix H H ℂ)
        (P : T → ℕ → Fin 2 → Matrix State (Fin ρ) ℂ)
        (Q : T → ℕ → Fin 2 → Matrix (Fin ρ) State ℂ)
        (left : T → Matrix (EndIndex s d) State ℂ)
        (right : T → Matrix State (EndIndex s d) ℂ)
        (weight : T → ℂ),
        (∀ z i a l x y, EntryRange k B (blocks z i a l x y)) →
        (∀ z i a x y, EntryRange k B (P z i a x y)) →
        (∀ z i a x y, EntryRange k B (Q z i a x y)) →
        (∀ z x y, EntryRange k B (left z x y)) →
        (∀ z x y, EntryRange k B (right z x y)) →
        (∀ z, EntryRange k B (weight z)) →
        ∀ F : ℂ → GaussianInt[X], F 0 = 0 →
        (∀ z : ℂ, ‖z‖ ≤ 2^k →
          (F z).natDegree ≤ D ∧ gaussianMass (F z) ≤ 2*(D:ℝ) ∧
          ‖z - gaussianEval gaussianPlus b 2 (F z)‖ ≤ 1/2^b) →
        let c' := fun z (i : Fin s) j a => (blocks z i.val j a).map (fun x => F x * Polynomial.X^b)
        let P' := fun z (i : Fin s) j => (P z i.val j).map F
        let Q' := fun z (i : Fin s) j => (Q z i.val j).map F
        let L' := fun z => (left z).map F
        let R' := fun z => (right z).map F
        let q := fun z => F (weight z)
        let p := fun e : ChainEntries s d t =>
          ∑ z, assignedChain (c' z) (P' z) (Q' z) (q z) (L' z) (R' z) e
        let supp := fun e => gaussianSupport N (p e)
        let coeffs := fun e => gaussianRealCoeff N (p e)
        let e := streamEntries s d t
        let Zfinal := fun x => dyadicTrunc (supp (e x)) (coeffs (e x)) (seq j)
        let M := fun v => u29M (c' v) (P' v) (Q' v)
        let L := fun v => (L' v).submatrix id (u29Swap I H A)
        let R := fun v => (R' v).submatrix (u29Swap I H A) id
        ∃ w : Fin (2*N+1) → ℂ, (∀ i, laurentNodes N i ≠ 0) ∧
          grouped s d t (Zfinal ∘ e.symm) =
            ∑ a : (Fin (2*N+1) × Bool) × T,
              let z := laurentNodes N a.1.1
              let f := if a.1.2 then gaussianPlus else gaussianMinus
              (w a.1.1 / 2) • (gaussianEval f b z (q a.2) •
                chainOutput (t := t) (fun bits i => (M a.2 bits i).map (gaussianEval f (2*b) z))
                  ((R a.2).map (gaussianEval f b z)) ((L a.2).map (gaussianEval f b z))) := by
  filter_upwards [u29_fixed_mass_degree_application scale hk C₀] with j bound
  intro U k b t T H I ft fh dh fi di s d A ρ hs hd width card State N D
  intro B blocks P Q left right weight hb hp hq hl hr hw F hz hF c' P' Q' L' R' q p supp coeffs
  intro e Zfinal M L R
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hpdeg,_,_⟩ :=
    bound T H I s d A ρ hs hd width card B blocks P Q left right weight hb hp hq hl hr hw F hz hF
  have rel (y : ChainEntries s d t) : p y = ∑ v, weightedChain (q v) (M v) (L v) (R v) y :=
    (u29AssignedSum (I' := fun _ : T => I) (H' := fun _ => H)
      (a := fun _ => A) (r := fun _ => ρ) c' P' Q' q L' R' y N).1
  obtain ⟨w,hw'⟩ := u29NodeSum b (seq j) q M L R p rel hpdeg
  refine ⟨w,laurentNodes_ne_zero N,?_⟩
  have reorder : Zfinal ∘ e.symm = fun y => dyadicTrunc (supp y) (coeffs y) (seq j) := by
    funext y
    simp only [Function.comp_apply, Zfinal, Equiv.apply_symm_apply]
  rw [reorder]
  exact hw'

#print axioms u29_actual_laurent_nodes
end Q484.Unnumbered20
