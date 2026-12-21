import JActualHeightIntegerColumns
namespace Q484.Height
open IsLocalRing
set_option maxHeartbeats 3000000

theorem actualIntegralProjectedBasis {p : ℕ} [Fact p.Prime]
    {I : Type} [Fintype I] [DecidableEq I]
    (N : Submodule ℤ_[p] (I → ℤ_[p])) (a : ℕ)
    (cover : ∀ z : I → ℤ_[p], (p : ℤ_[p]) ^ a • z ∈ N)
    (b : Module.Basis I ℤ_[p] N) :
    ∃ B : Matrix I I ℤ, ∃ c : Module.Basis I ℤ_[p] N,
      ∀ i, (c i : I → ℤ_[p]) = fun j => (B j i : ℤ_[p]) := by
  obtain ⟨B,hB⟩ := actualIntegerColumns N a b
  have hp : residue ℤ_[p] (p : ℤ_[p]) = 0 := by
    by_contra h
    have hu := (residue_ne_zero_iff_isUnit _).mp h
    have bad := hu.map (PadicInt.toZModPow 1)
    rw [map_natCast] at bad
    have zero : (p : ZMod (p^1)) = 0 := by
      exact (congrArg (fun n : ℕ => (n : ZMod (p^1))) (pow_one p).symm).trans (ZMod.natCast_self (p^1))
    rw [zero] at bad
    exact bad.ne_zero rfl
  obtain ⟨y, hy, hd⟩ := actualProjectedDet N (p : ℤ_[p]) a cover b
    (fun i j => (B j i : ℤ_[p])) hB (residue ℤ_[p]) hp
  let D : Matrix I I ℤ_[p] := Matrix.of (fun i j => b.repr (y j) i)
  have hu : IsUnit D.det := (residue_ne_zero_iff_isUnit _).mp (by change residue ℤ_[p] (Matrix.of (fun i j => b.repr (y j) i)).det ≠ 0; rw [hd]; exact one_ne_zero)
  let f := Matrix.toLin b b D
  let g := Matrix.toLin b b D⁻¹
  have hgf : g.comp f = LinearMap.id := by
    dsimp [g, f]
    rw [← Matrix.toLin_mul, Matrix.nonsing_inv_mul D hu, Matrix.toLin_one]
  have hfg : f.comp g = LinearMap.id := by
    dsimp [g, f]
    rw [← Matrix.toLin_mul, Matrix.mul_nonsing_inv D hu, Matrix.toLin_one]
  let e : N ≃ₗ[ℤ_[p]] N :=
    { f with
      invFun := g
      left_inv := fun z => DFunLike.congr_fun hgf z
      right_inv := fun z => DFunLike.congr_fun hfg z }
  refine ⟨B,b.map e, ?_⟩
  intro i
  have hi : f (b i) = y i := by
    apply b.repr.injective
    apply Finsupp.ext
    intro j
    have eq : LinearMap.toMatrix b b f = D := (LinearMap.toMatrix b b).apply_symm_apply D
    have entry := congrArg (fun T : Matrix I I ℤ_[p] => T j i) eq
    simpa only [LinearMap.toMatrix_apply, D, Matrix.of_apply] using entry
  change (f (b i) : I → ℤ_[p]) = _
  rw [hi]
  exact hy i
end Q484.Height




