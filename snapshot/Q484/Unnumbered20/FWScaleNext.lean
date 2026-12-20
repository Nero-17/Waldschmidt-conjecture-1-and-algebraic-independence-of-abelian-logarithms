import Q484.Unnumbered20.SmallUse
import Q484.Unnumbered.AppAFWPriceN6

namespace Q484.Unnumbered20
open Q484.Tensor Q484.Stopping Filter Asymptotics Real

theorem fwScaleNext {κ : Type} [Fintype κ] [DecidableEq κ]
    {ι : Type*} {l : Filter ι} {m : ι → ℕ} {z H : ι → ℤ}
    (p : ∀ i, SmallNode κ (m i) (z i) (H i)) {D : ι → ℝ}
    (hD : ∀ᶠ i in l, 1 < D i)
    (hd : ∀ᶠ i in l, D i ≤ (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ))
    (hB : (fun i => log ((p i).B : ℝ)) =o[l] (fun i => log (D i))) :
    ∀ᶠ i in l, ((p i).B : ℝ) ≤ D i ^ ((1 : ℝ) / 9) ∧
      ∃ q : FWSideTest κ (m i) (z i) (H i), q.scale = D i ∧ q.B = (p i).B ∧
        q.n = (p i).n ∧ Nonempty (EqualSideTest κ (m i) (z i) (H i)) := by
  filter_upwards [hD, hd, hB.bound (by norm_num : (0 : ℝ) < 1 / 9)] with i hi hidx hb
  have hp : 0 < D i := zero_lt_one.trans hi
  have hpos : 1 ≤ ((p i).B : ℝ) := by exact_mod_cast (p i).pos
  change ‖log ((p i).B : ℝ)‖ ≤ 1 / 9 * ‖log (D i)‖ at hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.log_pos hi)] at hb
  have hs : ((p i).B : ℝ) ≤ D i ^ ((1 : ℝ) / 9) := by
    apply (Real.log_le_log_iff (zero_lt_one.trans_le hpos) (Real.rpow_pos_of_pos hp _)).mp
    rw [Real.log_rpow hp]
    exact (le_abs_self _).trans hb
  let x := p i
  let q : FWSideTest κ (m i) (z i) (H i) :=
    ⟨x.e,x.he,x.N,x.hn,x.S,x.hm,x.h,x.hs,x.enumS,x.hc,x.g,x.M,x.hg,x.n,x.B,
      x.a,x.lin,x.basis,x.T,x.hT,D i,hi,hidx,hs,x.s,x.dist⟩
  exact ⟨hs,q,rfl,rfl,rfl,q.equalSide⟩

#print axioms fwScaleNext
end Q484.Unnumbered20
