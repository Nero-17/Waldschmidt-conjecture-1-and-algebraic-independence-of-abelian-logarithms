import Q484.HeightFull.ChosenGridExp
namespace Q484.Height
open Q484.Upper Q484.Crystal Q484.HeightGrid
noncomputable section
variable {N : ℕ} [NeZero N] (I : Type) [LinearOrder I]

def chosenGridScale (n : ℕ) (hn : n.Coprime N) : CoordinateAut (Col I (PairIndex I)) N :=
  let u := ((ZMod.isUnit_iff_coprime n N).mpr hn).unit
  let f : TorsionCoords I N ≃ₗ[ZMod N] TorsionCoords I N :=
    { toFun := fun x => (u.val : ZMod N) • x
      invFun := fun x => (u⁻¹.val : ZMod N) • x
      left_inv := fun x => by dsimp only; rw [smul_smul,Units.inv_mul,one_smul]
      right_inv := fun x => by dsimp only; rw [smul_smul,Units.mul_inv,one_smul]
      map_add' := fun x y => smul_add _ _ _
      map_smul' := fun a x => smul_comm _ _ _ }
  (columnSplit I N).trans ((((LinearEquiv.refl (ZMod N) (ZMod N)).prodCongr f).prodCongr
    (LinearEquiv.refl (ZMod N) (PureCopies (ZMod N)))).trans (columnSplit I N).symm)

theorem chosenGridScale_split (n : ℕ) (hn : n.Coprime N) (w : Col I (PairIndex I) → ZMod N) :
    columnSplit I N (chosenGridScale I n hn w) =
      ((w .scalar,fun i => (-(n:ZMod N)*w (.log i 0),-(n:ZMod N)*w (.log i 1)),
        fun j => -(n:ZMod N)*w (.center j)),(columnSplit I N w).2) := by
  unfold chosenGridScale
  simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl
  · funext i
    exact Prod.ext ((mul_neg (n:ZMod N) _).trans (neg_mul _ _).symm)
      ((mul_neg (n:ZMod N) _).trans (neg_mul _ _).symm)
  · funext j
    exact (mul_neg (n:ZMod N) _).trans (neg_mul _ _).symm

theorem chosenGridExpOrbit {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (expE : (ℂ × ℂ) →+ A)
    (β : killedBy N B ≃+ ZMod N × ZMod N) (ι : B →+ A)
    (period : ∀ v : ℤ × ℤ, ι (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val =
      expE (Ω ((v.1:ℂ)/N,(v.2:ℂ)/N)))
    (L : Type) [Field L] [IsAlgClosed L] [Algebra L ℂ]
    (idx : Fin d ≃ Col I (PairIndex I)) (D : CoordinateAut (Col I (PairIndex I)) N)
    (x : Multiplicative (Fin d → ZMod N)) (n : ℕ) (hn : n.Coprime N) (hpos : 0 < n) :
    let act := D.trans (chosenGridScale I n hn).symm
    let w := D (x.toAdd ∘ idx.symm)
    let t := (columnSplit I N w).1
    let θ := (normalizedEquiv (n:ℂ) (Nat.cast_ne_zero.mpr hpos.ne')).symm
      (hpComplexCenter (orbitGridPerm idx act x) ∘ idx.symm)
    complexSampleArguments Ω (2 * Real.pi * Complex.I) expE θ =
      (((t.1.val:ℂ)/N),fun i => ι (β.symm (t.2.1 i)).val,
       fun j => algebraMap L ℂ (((canonicalBettiRoot L N (NeZero.ne N)).symm (t.2.2 j)).val.toMul : L),
       Sum.elim (fun j => ι (orbitPurePoint β w true j))
         (fun j => ι (orbitPurePoint β w false j))) := by
  intro act w t θ
  have h := chosenGridExp Ω expE β ι period L idx act x (n:ℤ) (by rw [Int.cast_natCast]; exact Nat.cast_ne_zero.mpr hpos.ne')
  simp only [Int.cast_natCast] at h
  have hw := chosenGridScale_split I n hn (act (x.toAdd ∘ idx.symm))
  rw [show chosenGridScale I n hn (act (x.toAdd ∘ idx.symm)) = w from
    (chosenGridScale I n hn).apply_symm_apply _] at hw
  unfold θ t orbitPurePoint
  rw [hw]
  refine h.trans ?_
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  funext j
  cases j <;> rfl

#print axioms chosenGridExpOrbit
#print axioms chosenGridScale_split
end
end Q484.Height





