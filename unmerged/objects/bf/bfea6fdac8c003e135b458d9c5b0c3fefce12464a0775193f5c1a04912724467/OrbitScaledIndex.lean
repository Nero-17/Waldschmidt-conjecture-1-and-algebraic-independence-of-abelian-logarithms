import Q484.HeightFull.OrbitSmallerIndex
import Q484.SignedFull.ScaledSampling
import Q484.Scales.Product
namespace Q484.Height
open Q484.Main Q484.QuantTheta Q484.MovingCompare Q484.Stopping Q484.Tensor
open Q484.Upper Q484.NodeVary Module Q484.Scales Q484.Signed Filter
open Q484.Readout Q484.Crystal
open scoped Classical
set_option maxHeartbeats 1800000
theorem orbitScaledIndex {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]
    {r d b : ℕ} {j : ℕ → ℕ} (e : Fin d ≃ Col I J)
    (v : Col I J → ℂ) (hb : 0 < b)
    (stop : ∀ᶠ t in atTop, markStopped r (Fintype.card (MarkWord I J (2*r))) v
      (cutoff b t) (level b (Fintype.card (MarkWord I J (2*r))) t) (j t)) :
    ∀ᶠ t in atTop,
      let n := Fintype.card (MarkWord I J (2*r))
      let F := stageForms (symmetryForms (Col I J) (2*r)) (pureCoordinates (2*r) v)
        (cutoff b t) (stageError n (level b n t)) (j t)
      let idx := Equiv.arrowCongr (Equiv.refl (Fin (2*r))) e
      let pool := scaledPool b j t
      letI : ∀ l : ↥pool, Fact l.val.Prime := fun l => ⟨(Finset.mem_filter.mp l.property).2⟩
      ∀ {N q : ℕ} [NeZero N] (hq : q ∣ N) (hd : ∀ l : ↥pool, l.val ∣ N)
        (B : ∀ l : ↥pool, Submodule (ZMod l.val) (MarkWord I J (2*r) → ZMod l.val)),
        (∀ l : ↥pool, IsCompl (reducedEquationLattice l.val F) (B l)) →
        let S := samplingSubgroup (fun _ : Fin (2*r) => (Col.scalar : Col I J)) pool hq hd B
        let S' := S.map (permute idx N).toAddMonoidHom
        (∀ (γ : CoordinateAut (Fin (2*r) → Fin d) N)
          (U : Submodule ℚ ((Fin (2*r) → Fin d) → ℚ)),
          finrank ℚ U < finrank ℚ (equationSpace ℚ F) →
          degree b t (j t) ≤ (S'.map γ.toAddEquiv.toAddMonoidHom ⊔
            (rationalLattice U).toAddSubgroup.map (reduceIntegral N)).index) ∧
        ∀ (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
          (U : Submodule ℚ ((Fin (2*r) → Fin d) → ℚ)),
          finrank ℚ U < finrank ℚ (equationSpace ℚ F) →
          degree b t (j t) ≤ (relabelGroup g S' ⊔ (lattice U).toAddSubgroup.map (reduceIntegral N)).index := by
  have hj := stop.mono fun _ hs => hs.1
  have bounds (t : ℕ) (p : ℕ) (hp : p ∈ scaledPool b j t) :
      window b t (j t) ≤ p ∧ p ≤ 2 * window b t (j t) := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    exact ⟨hl.le,hu⟩
  have hp := eventually_prime_set hb hj one_pos (scaledPool b j) (by
    filter_upwards with t
    exact ⟨bounds t,fun p h => (Finset.mem_filter.mp h).2,by simp [scaledPool]⟩)
  have hy := along_stages hj (P := fun t i => 1 ≤ window b t i)
      (fun i _ => (window_top hb i).eventually (eventually_ge_atTop 1))
  filter_upwards [hp,hy] with t hc ht
  intro n F idx pool N q nz hq hd B h S S'
  letI : ∀ l : ↥pool, Fact l.val.Prime := fun l => ⟨(Finset.mem_filter.mp l.property).2⟩
  have hD : degree b t (j t) ≤ ∏ l ∈ pool, l :=
    pow_le_product ht (bounds t) (by change Q484.Scales.count b t (j t) ≤ (scaledPool b j t).card; have := hc.1; omega)
  have H := orbitSmallerIndex (w:=finrank ℚ (equationSpace ℚ F)) (D:=degree b t (j t))
    idx S (fun γ U hu => sampling_smaller_index _ pool hq hd F B h γ U hu _ hD)
  exact ⟨H,stopping_relabel_index H⟩

#print axioms orbitScaledIndex
end Q484.Height


