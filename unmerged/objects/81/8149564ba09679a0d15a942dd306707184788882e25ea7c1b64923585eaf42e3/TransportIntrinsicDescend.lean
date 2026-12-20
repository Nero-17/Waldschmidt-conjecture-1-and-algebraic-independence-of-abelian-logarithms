import Q484.CrystalFull.TransportLineIntrinsic
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing
variable {K E : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedField E] [CharZero E] [IsUltrametricDist E] [CompleteSpace E]
local notation "Ball" => traceTransportBall K

theorem TransportLineIntrinsic.descendAlong
    (ι : K →+* E) (hi : Isometry ι) (j : Ball →+* traceTransportBall E)
    (hj : ∀ x : Ball, (j x : E) = ι x)
    {H H' : WeierstrassCurve Ball} {T : Matrix (Fin 2) (Fin 2) E}
    (same : H.map (residue _) = H'.map (residue _))
    (p : K) (hp : p ≠ 0) (hs : ‖p‖ < 1)
    (a : TransportLineIntrinsic (H.map j) (H'.map j) T)
    (descend : ∀ (u : K) (d : Fin 5 → Ball),
      TransportLineFive (H.map j) (j ∘ d) (ι u) T →
      ∃ U, TransportLineFive H d u U ∧ U.map ι = T) :
    ∃ U, TransportLineIntrinsic H H' U ∧ U.map ι = T := by
  have lift (u : Ball) (d : Fin 5 → Ball) (hu : ‖(u:K)‖ < 1)
      (diff : ∀ i, jetModelCoeffs H' i = jetModelCoeffs H i + u*d i) :
      ∃ U, TransportLineFive H d (u:K) U ∧ U.map ι = T := by
    apply descend u d
    rw [← hj]
    apply a (j u) (j ∘ d)
    · rw [hj, ← dist_zero_right, ← map_zero ι, hi.dist_eq, dist_zero_right]
      exact hu
    · intro i
      have e (W : WeierstrassCurve Ball) : jetModelCoeffs (W.map j) i = j (jetModelCoeffs W i) := by
        fin_cases i <;> rfl
      rw [e,e,diff,map_add,map_mul]
      rfl
  have small (z : Ball) (e : residue Ball z = 0) : ‖(z:K)‖ < 1 := by
    have h := (jetModelBall_residue_eq_iff z 0).mp (e.trans (map_zero _).symm)
    simpa using h
  obtain ⟨u,d,_,hu,diff⟩ := jetModelBallShift_reduction (residue Ball) small H H' same p hp hs
  obtain ⟨U,_,eq⟩ := lift u d hu diff
  refine ⟨U,?_,eq⟩
  intro v e hv de
  obtain ⟨V,hV,eqV⟩ := lift v e hv de
  have h : V = U := by
    ext i k
    exact hi.injective (congrArg (fun M => M i k) (eqV.trans eq.symm))
  exact h ▸ hV
#print axioms TransportLineIntrinsic.descendAlong
end Q484.CrystalFull
