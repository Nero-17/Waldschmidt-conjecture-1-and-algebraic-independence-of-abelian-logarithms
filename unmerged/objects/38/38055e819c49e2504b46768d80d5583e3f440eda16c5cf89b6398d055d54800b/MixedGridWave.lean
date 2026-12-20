import Q484.MixedFull.SignedSample
import Q484.Readout.GridComplete
namespace Q484.Mixed
open Q484.Readout Q484.Main Matrix
open scoped Fin.CommRing Classical
noncomputable section
set_option maxHeartbeats 2500000

theorem mixedWaveMatrix {d N : ℕ} [NeZero N]
    (T : (Fin d → ZMod N) ≃+ (Fin d → ZMod N)) :
    ∃ g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ, ∀ x, g.val.mulVec x = T x := by
  let A := T.toAddMonoidHom.toZModLinearMap N
  let B := T.symm.toAddMonoidHom.toZModLinearMap N
  have hl : B.comp A = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact T.symm_apply_apply x
  have hr : A.comp B = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact T.apply_symm_apply x
  refine ⟨⟨LinearMap.toMatrix' A,LinearMap.toMatrix' B,?_,?_⟩,?_⟩
  · rw [← LinearMap.toMatrix'_comp,hr,LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp,hl,LinearMap.toMatrix'_id]
  · intro x
    change (LinearMap.toMatrix' A).mulVec x = _
    rw [LinearMap.toMatrix'_mulVec]
    rfl


variable {A : Type} {d N : ℕ} [NeZero N]
def mixedResidue (d N : ℕ) [NeZero N] : (Fin d → ZMod N) ≃ (Fin d → Fin N) where
  toFun := residuePoint
  invFun := fun v i => ((v i).val : ZMod N)
  left_inv := fun y => funext fun i => ZMod.natCast_zmod_val _
  right_inv := by
    intro y
    funext i
    apply Fin.ext
    exact ZMod.val_natCast_of_lt (y i).isLt

def gridEncoding (e : Fin d ≃ Letter A) (N : ℕ) [NeZero N] :
    FullGrid A N ≃+ (Fin d → ZMod N) where
  toEquiv := ((fullGridEquiv A N).trans (Equiv.arrowCongr e.symm (Equiv.refl _))).trans
    (mixedResidue d N).symm
  map_add' := by
    intro x y
    funext i
    change ((fullGridEquiv A N (x+y) (e i)).val : ZMod N) =
      (fullGridEquiv A N x (e i)).val + ((fullGridEquiv A N y (e i)).val : ZMod N)
    have h (u : FullGrid A N) : ((fullGridEquiv A N u (e i)).val : ZMod N) =
        globalRow u.1.val u.2.1 u.2.2 (e i) := congrFun (fullGridEquiv_cast A N u) (e i)
    rw [h,h,h]
    rcases e i with (_ | i | ij)
    · change ((x.1 + y.1).val : ZMod N) = x.1.val + (y.1.val : ZMod N)
      rw [Fin.val_add, ZMod.natCast_mod, Nat.cast_add]
    · rfl
    · rfl

def mixedOrder (e : Fin d ≃ Letter A) (N : ℕ) [NeZero N] :
    Multiplicative (Fin d → ZMod N) ≃ FullGrid A N :=
  Multiplicative.toAdd.trans (gridEncoding e N).symm.toEquiv

theorem mixedGridWave (e : Fin d ≃ Letter A) (s p : FullGrid A N ≃+ FullGrid A N) :
    ∃ g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ, ∀ y : Multiplicative (Fin d → ZMod N),
      fullGridEquiv A N (p (s (mixedOrder e N y))) ∘ e = residuePoint (g.val.mulVec y.toAdd) := by
  let q := gridEncoding e N
  obtain ⟨g,hg⟩ := mixedWaveMatrix (((q.symm.trans s).trans p).trans q)
  refine ⟨g,fun y => ?_⟩
  rw [hg]
  let v := p (s (mixedOrder e N y))
  change fullGridEquiv A N v ∘ e = residuePoint (gridEncoding e N v)
  exact ((mixedResidue d N).apply_symm_apply
    (fullGridEquiv A N v ∘ e)).symm
#print axioms mixedGridWave
end
end Q484.Mixed
