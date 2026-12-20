import Q484.Height.ColumnLinear
import Q484.Height.EllipticImage

namespace Q484.Height
open Q484.Crystal

variable {E Γ I : Type} [AddCommGroup E] [Group Γ] [DistribMulAction Γ E]
  [LinearOrder I] (N : ℕ) [Fact N.Prime] (R Q : E) (hQ : N • Q = R)
  (fixed : ∀ g : Γ, g • R = R) (b : killedBy N E ≃+ TorsionCoords I N)

/-- Scaling the marked point changes only the input scalar in the torsion
coordinates. The acting element, division point and basis are kept fixed. -/
theorem markedActionJoint_scale (g : Γ) (n : ℤ)
    (hs : N • (n • Q) = n • R) (fix : ∀ a : Γ, a • (n • R) = n • R)
    (x : MOneCoords I (ZMod N)) :
    (markedInBasis N (n • R) fix (mOneBasis N (n • R) (n • Q) hs b) g x).2 =
      (markedInBasis N R fixed (mOneBasis N R Q hQ b) g
        ((n : ZMod N) * x.1, x.2)).2 := by
  rw [← columnBasis_prime N (n • R) (n • Q) hs b,
    ← columnBasis_prime N R Q hQ b, column_formula, column_formula]
  obtain ⟨_, _, hd⟩ := divisionCocycle_scale N n R Q hQ fixed g
  have cast (v : TorsionCoords I N) : (n : ZMod N) • v = n • v := by
    rw [Int.cast_smul_eq_zsmul]
  rw [hd, map_zsmul, ← cast]
  change _ + x.1 • ((n : ZMod N) • _) = _ + ((n : ZMod N) * x.1) • _
  rw [← mul_smul, mul_comm (x.1)]

/-- Every unscaled translation gives one simultaneous family of translations
on all multiples. The central error scales with the mark, while the Weil
pairing term is unchanged. This also holds at multiples divisible by N. -/
theorem markedActionJoint (e : ZMod N) (u : I → ZMod N × ZMod N)
    (c : PairIndex I → ZMod N) (g : Γ)
    (act : ∀ y, withPureCopies (markedInBasis N R fixed (mOneBasis N R Q hQ b)) g y =
      heisenberg e 1 u c y) (n : ℤ)
    (hs : N • (n • Q) = n • R) (fix : ∀ a : Γ, a • (n • R) = n • R) :
    ∀ y, withPureCopies (markedInBasis N (n • R) fix
        (mOneBasis N (n • R) (n • Q) hs b)) g y =
      heisenberg e (n : ZMod N) u (fun p => (n : ZMod N) * c p) y := by
  intro y
  let z : Col I (PairIndex I) → ZMod N := fun a => match a with
    | .scalar => (n : ZMod N) * y .scalar
    | a => y a
  have hscl := markedActionJoint_scale N R Q hQ fixed b g n hs fix
    ((splitPureCopies I (ZMod N) y).1)
  funext a
  cases a with
  | scalar =>
    change (markedInBasis N (n • R) fix (mOneBasis N (n • R) (n • Q) hs b)
      g (splitPureCopies I (ZMod N) y).1).1 = y .scalar
    rw [← columnBasis_prime N (n • R) (n • Q) hs b, column_formula]
    rfl
  | fixed => rfl
  | moving => rfl
  | log i t =>
    refine Eq.trans (congrArg (fun v : TorsionCoords I N =>
      if t = 0 then (v.1 i).1 else (v.1 i).2) hscl) ?_
    refine Eq.trans (congrFun (act z) (.log i t)) ?_
    simp [heisenberg, rawMarkAction, z]
  | center p =>
    refine Eq.trans (congrArg (fun v : TorsionCoords I N => v.2 p) hscl) ?_
    refine Eq.trans (congrFun (act z) (.center p)) ?_
    simp only [heisenberg, rawMarkAction, z]
    ring

end Q484.Height
