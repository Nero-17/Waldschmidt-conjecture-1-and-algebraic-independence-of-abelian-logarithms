import Q484.MixedFull.ProductJet
import Q484.MixedFull.JetConvolution

namespace Q484.Mixed
open Q484.Local Q484.Smooth MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

theorem productBeforeLift {F I G V Ω S : Type} [Field F] [NumberField F]
    [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    {d J : ℕ} (places : Finset S) (K : ↥places → Type) [∀ v, NormedField (K v)]
    [∀ v, IsUltrametricDist (K v)]
    (embed : ∀ v, F →+* K v) (point : ∀ v, V → K v)
    (e : I ≃ JetIndex d J × G) (shift : S → Equiv.Perm G)
    (a b : Ω → G → (Fin d → ℕ) → F)
    (P Q : Ω → G → (Fin d → ℕ) → MvPolynomial V F)
    (proj trim : Matrix (JetIndex d J × G) (JetIndex d J × G) F)
    (except : ↥places → Ω → Finset G) (deleted degree D₁ D₂ : ℕ)
    (H prec cost limit A B ε δ : ℝ)
    (hD : D₁+D₂ ≤ degree) (herr : max (ε*B) (A*δ) ≤ (2:ℝ)^(-40*prec))
    (hp : ∀ u y j, (∑ i, j i) ≤ J → (P u y j).totalDegree ≤ D₁)
    (hq : ∀ u y j, (∑ i, j i) ≤ J → (Q u y j).totalDegree ≤ D₂)
    (hbad : ∀ v u, Fintype.card (JetIndex d J) * (except v u).card ≤ deleted) :
    let Y := JetIndex d J × G
    let π := fun v => productPerm d J (shift v)
    let Z := fun u => productJet J (fun y => jetConvolution (a u y) (b u y))
    let raw := fun u => productJet J (fun y => jetConvolution (P u y) (Q u y))
    let φ := fun v => (eval (point v)).comp (MvPolynomial.map (embed v))
    let sample := fun (v : ↥places) u => ((waveShear (π v.val) (raw u)).map
      (MvPolynomial.map (embed v))).map (eval (point v))
    (∀ v u y, y ∉ except v u → ∀ j, (∑ i, j i) ≤ J →
      ‖embed v (a u y j) - φ v (P u (shift v.val y) j)‖ ≤ ε ∧
      ‖φ v (P u (shift v.val y) j)‖ ≤ A) →
    (∀ v u y, y ∉ except v u → ∀ j, (∑ i, j i) ≤ J →
      ‖embed v (b u y j) - φ v (Q u (shift v.val y) j)‖ ≤ δ ∧
      ‖embed v (b u y j)‖ ≤ B) →
    (∀ v u i j, ‖embed v ((Z u * proj) i j)‖ ≤ (2:ℝ)^H) →
    (∀ u (σ : F →+* ℂ) i j d,
      ‖σ (((raw u * trim.map (C : F →+* MvPolynomial V F) : Matrix Y Y (MvPolynomial V F)) i j).coeff d)‖ ≤ (2:ℝ)^limit) →
    jointEnvelope (K := F) (fun z => ∃ u i j d,
      ((raw u * trim.map (C : F →+* MvPolynomial V F) : Matrix Y Y (MvPolynomial V F)) i j).coeff d = z) cost →
    (∀ v u i j, ‖(sample v u * (waveShear (π v.val) trim).map (embed v)) i j‖ ≤ (2:ℝ)^H) →
    let perm := fun v => (e.trans (π v)).trans e.symm
    let raw' := fun u => (raw u).submatrix e e
    let Z' := fun u => (Z u).submatrix e e
    let proj' := proj.submatrix e e
    let trim' := trim.submatrix e e
    let sample' := fun (v : ↥places) u => ((waveShear (perm v.val) (raw' u)).map
      (MvPolynomial.map (embed v))).map (eval (point v))
    let corrected := fun s : ↥places × Ω =>
      waveShear (perm s.1.val) (raw' s.2) * (waveShear (perm s.1.val) trim').map (C : F →+* MvPolynomial V F)
    ∃ original : ∀ v, Ω → Matrix I I (K v),
    (∀ u, (Z u * proj).submatrix e e = Z' u * proj') ∧
    (∀ u i j, (raw' u i j).totalDegree ≤ degree) ∧
    (∀ v u, ((Z' u).map (embed v) - original v u).rank ≤ deleted) ∧
    (∀ v u i j, ‖embed v ((Z' u * proj') i j)‖ ≤ (2:ℝ)^H) ∧
    (∀ u (σ : F →+* ℂ) i j d,
      ‖σ (((raw' u * trim'.map (C : F →+* MvPolynomial V F) : Matrix I I (MvPolynomial V F)) i j).coeff d)‖ ≤ (2:ℝ)^limit) ∧
    (∀ v u i j, ‖(original v u - sample' v u) i j‖ ≤ (2:ℝ)^(-40*prec)) ∧
    (∀ v u i j, ‖(sample' v u * (waveShear (perm v.val) trim').map (embed v)) i j‖ ≤ (2:ℝ)^H) ∧
    jointEnvelope (K := F) (fun z => ∃ s i j d, (corrected s i j).coeff d = z) cost ∧
    (1-proj').rank = (1-proj).rank ∧ (1-trim').rank = (1-trim).rank := by
  intro Y π Z raw φ sample ha hb hz arch env hc
  let bad := fun v u => (Finset.univ (α := JetIndex d J)) ×ˢ except v u
  have hd : ∀ u i j, (raw u i j).totalDegree ≤ degree := by
    intro u
    apply productJet_degree
    intro y j hj
    refine (jetConvolution_degree (A := D₁) (B := D₂) _ _ ?_ ?_).trans hD
    · exact fun l hl => hp u y l ((Finset.sum_le_sum (fun i _ => hl i)).trans hj)
    · exact fun l hl => hq u y l ((Finset.sum_le_sum (fun i _ => hl i)).trans hj)
  have count : ∀ v u, (bad v u).card ≤ deleted := by
    intro v u
    simpa only [bad,Finset.card_product,Finset.card_univ] using hbad v u
  refine reindexBeforeLift places K embed point e π raw Z proj trim bad deleted degree H prec cost limit
    hd count hz arch env ?_ hc
  intro v u
  refine productJet_close _ _ (shift v.val) (embed v) (point v) (except v u)
    (by positivity) ?_
  intro y hy j hj
  refine (jetConvolution_close (embed v) (φ v) (a u y) (b u y)
    (P u (shift v.val y)) (Q u (shift v.val y)) (A := A) (B := B) (ε := ε) (δ := δ)
    (j := j) ?_ ?_).trans herr
  · exact fun l hl => ha v u y hy l ((Finset.sum_le_sum (fun i _ => hl i)).trans hj)
  · exact fun l hl => hb v u y hy l ((Finset.sum_le_sum (fun i _ => hl i)).trans hj)

#print axioms productBeforeLift
end Q484.Mixed

