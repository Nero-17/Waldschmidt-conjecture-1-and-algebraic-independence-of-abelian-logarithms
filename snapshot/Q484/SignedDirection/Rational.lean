import Q484.SignedDirection.Bilinear
import Q484.SignedFull.MordellBasis
import Q484.Rank.TensorLog

namespace Q484.Signed
open Module Q484.Height Q484.Rank
open scoped TensorProduct
noncomputable section

variable {G K L : Type*} [AddCommGroup G] [Field K] [CharZero K] [Field L] [CharZero L]
    {b h : G → K}

private theorem mordell_ext {V : Type*} [AddCommGroup V] [Module ℚ V]
    {f g : (ℚ ⊗[ℤ] G) →ₗ[ℚ] V} (agree : ∀ x, f (rationalTensor G x) = g (rationalTensor G x)) :
    f = g := by
  apply LinearMap.ext
  intro x
  obtain ⟨a,ha,y,hy⟩ := rationalTensor_denominator x
  have hz : (a : ℚ) • (f x - g x) = 0 := by
    rw [Int.cast_smul_eq_zsmul, smul_sub, ← map_zsmul, ← map_zsmul, hy, agree, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by exact_mod_cast ha))

def mordellLog (q : G →+ K) (incl : K →ₐ[ℚ] L) : (ℚ ⊗[ℤ] G) →ₗ[ℚ] L :=
  incl.toLinearMap.comp (rationalLift q)

theorem mordellLog_apply (q : G →+ K) (incl : K →ₐ[ℚ] L) (x : G) :
    mordellLog q incl (rationalTensor G x) = incl (q x) := by
  change incl (rationalLift q (rationalTensor G x)) = _
  rw [rationalLift_apply]

private def mordellRows (hh : BernardiNormalized b h) (incl : K →ₐ[ℚ] L) :
    G →+ ((ℚ ⊗[ℤ] G) →ₗ[ℚ] L) where
  toFun x := mordellLog (bernardiPolarHom hh x) incl
  map_zero' := by
    apply mordell_ext
    intro y
    rw [mordellLog_apply, map_zero, AddMonoidHom.zero_apply, map_zero, LinearMap.zero_apply]
  map_add' x y := by
    apply mordell_ext
    intro z
    rw [LinearMap.add_apply, mordellLog_apply, mordellLog_apply, mordellLog_apply,
      map_add, AddMonoidHom.add_apply, map_add]

def mordellHeight (hh : BernardiNormalized b h) (incl : K →ₐ[ℚ] L) :
    (ℚ ⊗[ℤ] G) →ₗ[ℚ] (ℚ ⊗[ℤ] G) →ₗ[ℚ] L :=
  rationalLift (mordellRows hh incl)

theorem mordellHeight_apply (hh : BernardiNormalized b h) (incl : K →ₐ[ℚ] L) (x y : G) :
    mordellHeight hh incl (rationalTensor G x) (rationalTensor G y) =
      incl (heightPolar h x y) := by
  rw [mordellHeight, rationalLift_apply]
  exact mordellLog_apply (bernardiPolarHom hh x) incl y

theorem mordellHeight_symm (hh : BernardiNormalized b h) (incl : K →ₐ[ℚ] L) :
    ∀ x y, mordellHeight hh incl x y = mordellHeight hh incl y x := by
  have eq : mordellHeight hh incl = (mordellHeight hh incl).flip := by
    apply mordell_ext
    intro x
    apply mordell_ext
    intro y
    rw [LinearMap.flip_apply, mordellHeight_apply, mordellHeight_apply, hh.polar.1 x y]
  exact fun x y => DFunLike.congr_fun (DFunLike.congr_fun eq x) y

theorem mordellLog_unique (q : G →+ K) (incl : K →ₐ[ℚ] L)
    (Q : (ℚ ⊗[ℤ] G) →ₗ[ℚ] L) (hq : ∀ x, Q (rationalTensor G x) = incl (q x)) :
    Q = mordellLog q incl :=
  mordell_ext fun x => (hq x).trans (mordellLog_apply q incl x).symm

theorem mordellHeight_unique (hh : BernardiNormalized b h) (incl : K →ₐ[ℚ] L)
    (T : (ℚ ⊗[ℤ] G) →ₗ[ℚ] (ℚ ⊗[ℤ] G) →ₗ[ℚ] L)
    (hT : ∀ x y, T (rationalTensor G x) (rationalTensor G y) = incl (heightPolar h x y)) :
    T = mordellHeight hh incl :=
  mordell_ext fun x => mordell_ext fun y => (hT x y).trans (mordellHeight_apply hh incl x y).symm

variable [Module.Finite ℤ G]

theorem mordellLog_basis (q : G →+ K) (incl : K →ₐ[ℚ] L)
    (base : Basis (Fin (finrank ℤ G)) ℤ (G ⧸ Submodule.torsion ℤ G))
    (points : Fin (finrank ℤ G) → G)
    (lifted : ∀ i, (Submodule.torsion ℤ G).mkQ (points i) = base i) :
    ∀ i, mordellLog q incl ((mordell_basis G base points lifted).choose i) =
      incl (q (points (finCongr (mordell_finrank G) i))) := by
  intro i
  rw [(mordell_basis G base points lifted).choose_spec i]
  exact mordellLog_apply q incl _

theorem mordellHeight_basis (hh : BernardiNormalized b h) (incl : K →ₐ[ℚ] L)
    (base : Basis (Fin (finrank ℤ G)) ℤ (G ⧸ Submodule.torsion ℤ G))
    (points : Fin (finrank ℤ G) → G)
    (lifted : ∀ i, (Submodule.torsion ℤ G).mkQ (points i) = base i) :
    ∀ i j, mordellHeight hh incl ((mordell_basis G base points lifted).choose i)
      ((mordell_basis G base points lifted).choose j) =
      incl (heightPolar h (points (finCongr (mordell_finrank G) i))
        (points (finCongr (mordell_finrank G) j))) := by
  intro i j
  rw [(mordell_basis G base points lifted).choose_spec i,
      (mordell_basis G base points lifted).choose_spec j]
  exact mordellHeight_apply hh incl _ _

#print axioms mordellLog_unique
#print axioms mordellHeight_unique
#print axioms mordellHeight_symm
#print axioms mordellLog_basis
#print axioms mordellHeight_basis
end
end Q484.Signed
