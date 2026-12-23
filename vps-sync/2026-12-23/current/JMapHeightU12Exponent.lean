import Q484.NodeVary.Stopping
import Q484.NodeVary.StoppingRelabel
import Q484.NodeVary.StoppingPrecision
namespace Q484.NodeVary
open Q484.Tensor Q484.General Q484.Upper Q484.Readout Q484.Scales Q484.Stopping
open Q484.Main Q484.Criterion Q484.MovingCompare Filter Module MvPolynomial
open scoped Classical

theorem u12_exponent {θ : Type} [Fintype θ] [DecidableEq θ]
    {k d p : ℕ} {T : Matrix (Fin d) (Fin d) (MvPolynomial θ ℚ)}
    {h : Fin d → ℂ} {n m D : ℕ → ℕ} {F : ℕ → Set ((Fin k → Fin d) → ℤ)}
    (scale : PaperScale m D) (hn : Tendsto n atTop atTop)
    (st : ∀ᶠ r in atTop, StoppedAt T h k p (n r) (D r) (m r) (F r)) :
    ∀ᶠ r in atTop,
      (∀ v ∈ equationSpace ℂ (F r), ∀ x : θ → ℂ,
        (Q484.General.tensorMatrix k (T.map (eval₂Hom (Rat.castHom ℂ) x))).mulVec v ∈
          equationSpace ℂ (F r)) ∧
      Metric.infDist (fun x : Fin k → Fin d => ∏ i, h (x i))
        (equationSpace ℂ (F r) : Set _) ≤
          (2 : ℝ) ^ (-2 * ((m r : ℝ) * (D r : ℝ) ^ (2 * exponent d k))) ∧
      ∃ S : AddSubgroup ((Fin k → Fin d) → ZMod ((m r)^k)), S.index = m r ∧
        (∀ [NeZero ((m r)^k)] [Fintype S],
          sampledBounds (fun x => ∏ i, h (x i)) (m r) k ((m r)^k) S) ∧
        ∀ (g : Fin 2 → (Matrix (Fin d) (Fin d) (ZMod ((m r)^k)))ˣ)
          (U : Fin 2 → Submodule ℚ ((Fin k → Fin d) → ℚ)),
          (∀ j, finrank ℚ (U j) < finrank ℚ (equationSpace ℚ (F r))) →
          ∀ j, D r ≤ (relabelGroup (g j) S ⊔
            (lattice (U j)).toAddSubgroup.map (reduceIntegral ((m r)^k))).index := by
  have hm : ∀ᶠ r in atTop, m r ≤ 2 * n r := st.mono fun _ hs => hs.2.1
  filter_upwards [st, stopping_precision scale hm hn d k] with r hs hprec
  obtain ⟨_,_,_,hnear,_,hstable,S,hi,hbounds,hindex⟩ := hs
  refine ⟨hstable,hnear.trans hprec,S,hi,hbounds,?_⟩
  intro g U hu j
  exact stopping_relabel_index hindex (g j) (U j) (hu j)
end Q484.NodeVary
