import Q484.MixedFull.ProductAnalytic
import Q484.ChartPhysical.DivisionGridBox
namespace Q484.Mixed
open Q484.FourierCut Q484.Arch Q484.Smooth Q484.Local Q484.ChartPhysical MvPolynomial Filter Topology
open scoped Classical
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {d N J m L H bits R : ℕ} [NeZero N] {F A Vars : Type} [Field F] [Fintype A] [DecidableEq A]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "X" => JetIndex d J × G
local notation "I" => JetIndex d J × (Fin d → Fin N)
local notation "Y" => JetIndex d J × A

theorem productGridBox (τ : F →+* ℂ) (x : Vars → F)
    (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (M V : Matrix (Fin d) (Fin d) ℂ) (hVM : V * M = 1)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m^2)
    (e : G ≃ A) (s perm : Equiv.Perm A) (flat : A → Fin d → Fin N)
    (hp : ∀ y : G, flat (perm (s (e y))) = residuePoint (g.val.mulVec y.toAdd))
    (P Q : A → (Fin d → ℕ) → MvPolynomial Vars F)
    (chart cut : Finset A)
    (hc : chart.card * R^40 ≤ Fintype.card A) (ht : cut.card * R^40 ≤ Fintype.card A)
    {Ω : Set (Fin d → ℝ)} {η ε W : ℝ}
    (f b : (Fin d → ℂ) → ℂ) (hjet : retainedJets Ω η L H bits J (symbolDirections M) (f*b))
    (hε : (Fintype.card X:ℝ)*(1/2:ℝ)^bits ≤ ε)
    (hW : (2*(m:ℝ)^2+1)^d * 2^H ≤ W)
    (htube : ∀ y ∉ cut, 3 * η ≤ Metric.infDist (gridPoint (flat y)) Ωᶜ)
    (hg : ∀ y ∉ chart, 3 * η ≤ Metric.infDist (gridPoint (flat (perm y))) Ωᶜ →
      let c := fun j => (gridPoint (flat (perm y)) j : ℂ)
      AnalyticAt ℂ f c ∧ AnalyticAt ℂ b c ∧
      (∀ᶠ z in 𝓝 (0 : Fin d → ℂ), HasSum (fun k => τ (eval x (P y k)) * ∏ i, z i ^ k i)
        (f (c + ∑ i, z i • symbolDirections M i))) ∧
      (∀ᶠ z in 𝓝 (0 : Fin d → ℂ), HasSum (fun k => τ (eval x (Q y k)) * ∏ i, z i ^ k i)
        (b (c + ∑ i, z i • symbolDirections M i)))) :
    let p := Equiv.prodCongr (Equiv.refl (JetIndex d J)) e
    let raw := productJet J (fun y => jetConvolution (P y) (Q y))
    let left := (waveShear ((p.trans (productPerm d J s)).trans p.symm) (raw.submatrix p p)).map (eval x)
    let basis := signedColumns J (fun y : G => gridPoint (residuePoint (g.val.mulVec y.toAdd)))
      (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))
    ∃ (inv : Matrix I X ℂ) (err : Matrix X X ℂ) (B Z : Matrix I I ℂ),
      inv * basis = 1 ∧ inv * (left.map τ - err) * basis = B + Z ∧
      (∀ i j, frequencyBox L R i ≠ frequencyBox L R j → B i j = 0) ∧
      Z.rank * R^31 ≤ (2*d+2) * Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W := by
  intro p raw left basis
  let t := Equiv.prodCongr (Equiv.refl (JetIndex d J)) (e.trans s)
  have he : left = (raw.map (eval x)).submatrix t t := by
    apply Matrix.ext
    intro i j
    simp only [left, Matrix.map_apply, waveShear, Matrix.submatrix_apply, Equiv.trans_apply,
      Equiv.apply_symm_apply]
    rfl
  rw [he]
  refine divisionGridBox τ g M V hVM hl hr hn hm (e.trans s) perm flat hp _
    (fun y k => eval x (jetConvolution (P y) (Q y) k)) (evalProductJet x _) chart cut
    (keep := fun y => y ∉ chart) hc ht (f*b) hjet hε hW (fun _ h => h) htube ?_
  intro y hy hyt k _
  obtain ⟨hf,hb,hP,hQ⟩ := hg y hy hyt
  exact productAnalytic τ x (P y) (Q y) _ _ f b hf hb hP hQ k
#print axioms productGridBox
end Q484.Mixed
