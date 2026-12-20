import Q484.HeightFull.ChosenJinShift
namespace Q484.HeightGrid
open Q484.Crystal Q484.Height Q484.HeightDisk Q484.JointCrystal Q484.Upper
open scoped Classical
set_option maxHeartbeats 2200000
variable {I B G F L Y : Type} [LinearOrder I] [AddCommGroup B] [AddCommGroup G]
    [Field F] [CharZero F]
    [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
    {d N : ℕ} [NeZero N]
    (idx : Fin d ≃ Col I (PairIndex I)) (β : killedBy N B ≃+ ZMod N × ZMod N)

noncomputable def chosenJinShiftPerm (e : Y ≃ (Fin d → ZMod N))
    (r : I → ZMod N × ZMod N) (c : PairIndex I → ZMod N)
    (f : (I → ZMod N × ZMod N) → PairIndex I → ZMod N) : Equiv.Perm Y :=
  let lab : Y ≃ Multiplicative (Fin d → ZMod N) := e.trans Multiplicative.ofAdd
  lab.trans ((rankArchShift idx r c (fun _ a _ => f a)).trans lab.symm)

theorem chosenJinShiftMove (e : Y ≃ (Fin d → ZMod N))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (cop : ¬ p ∣ N) (n : ℕ) (g : F →+* L) (pt : I → L)
    (hz : ∀ i, ‖pt i‖ ≤ ((p:ℝ)^6)⁻¹)
    (E : WeierstrassCurve L) [E.IsElliptic] (W Z : PowerSeries L)
    (D : AddSubgroup E.toAffine.Point) (param : parameterDisk p L ≃+ D)
    (he : ∀ q : parameterDisk p L, (param q).val = longGroupPoint E W Z q.val)
    (inc : B →+ E.toAffine.Point) (inj : Function.Injective inc)
    (size : Nat.card {a : E.toAffine.Point // N • a = 0} = N^2)
    (π : I → G →+ B) (R Q : G) (hQ : N • Q = n • R)
    (hR : ∀ i, inc (π i R) = longGroupPoint E W Z (pt i)) :
    ∃ r : I → ZMod N × ZMod N,
    ∀ (c : PairIndex I → ZMod N) (f : (I → ZMod N × ZMod N) → PairIndex I → ZMod N)
      (y : Y) (i : I),
    let shift := chosenJinShiftPerm idx e r c f
    let a := e y (idx.symm .scalar)
    let T := curveBoxMarkedPoint β 0 i a (curveBoxPair idx (.inl i) (e (shift y)))
    let A := curveBoxMarkedPoint β (fun j => π j Q) i a (curveBoxPair idx (.inl i) (e y))
    N • T = 0 ∧ N • A = (a.val*n) • π i R ∧
    ‖g (((a.val*n:ℕ):F)/N) * pt i‖ ≤ ((p:ℝ)^6)⁻¹ ∧
    inc A = inc T + longGroupPoint E W Z (g (((a.val*n:ℕ):F)/N) * pt i) := by
  have small (i : I) : π i R ∈ D.comap inc := by
    change inc (π i R) ∈ D
    rw [hR i, ← show (param ⟨pt i,hz i⟩).val = longGroupPoint E W Z (pt i) from he _]
    exact (param _).property
  obtain ⟨r,_,run⟩ := chosenJinShift idx β p cop n inc inj D param size π R Q hQ small
  refine ⟨r,?_⟩
  intro c f y i shift a T A
  have hshift : e (shift y) = (rankArchShift idx r c (fun _ a _ => f a)
      (Multiplicative.ofAdd (e y))).toAdd := by
    exact e.apply_symm_apply _
  unfold T
  rw [hshift]
  obtain ⟨hT,hA,hs⟩ := run c f (Multiplicative.ofAdd (e y)) i
  exact ⟨hT,hA,chosenJinMove p cop (a.val*n) g pt i (hz i) E W Z D param he inc
    (AddMonoidHom.id B) (π i R) A _ hT hA hs (hR i)⟩
#print axioms chosenJinShiftMove
end Q484.HeightGrid
