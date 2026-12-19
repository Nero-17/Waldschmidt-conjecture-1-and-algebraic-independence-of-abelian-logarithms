import Q484.SingleCrystal.CurveSignedKummer

namespace Q484.JointCrystal
open Q484.Height Q484.Division
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry
open Filter Q484.Mixed Q484.Projection.ProjectiveChart
attribute [local instance] weierstrassKernelAction weierstrassKernelUnits
local instance entry75BertrandPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 8192

private theorem entry75IntegerProjectionRows (I A : Type) [DecidableEq I] [AddCommGroup A] :
    ∃ maps : AddSubgroup ((I → A) →+ A), (∀ i, detectorProjection i ∈ maps) ∧
      ∀ f ∈ maps, ∀ i : I, ∃ n : ℤ, ∀ z : A, f (Pi.single i z) = n • z := by
  let maps : AddSubgroup ((I → A) →+ A) :=
    { carrier := { f | ∀ i : I, ∃ n : ℤ, ∀ z : A, f (Pi.single i z) = n • z }
      zero_mem' := fun _ => ⟨0, fun z => by simp⟩
      add_mem' := by
        intro f g hf hg i
        obtain ⟨n, hn⟩ := hf i
        obtain ⟨m, hm⟩ := hg i
        exact ⟨n + m, fun z => by rw [AddMonoidHom.add_apply, hn, hm, add_smul]⟩
      neg_mem' := by
        intro f hf i
        obtain ⟨n, hn⟩ := hf i
        exact ⟨-n, fun z => by rw [AddMonoidHom.neg_apply, hn, neg_smul]⟩ }
  refine ⟨maps, ?_, fun _ hf => hf⟩
  intro i j
  refine ⟨if i = j then 1 else 0, fun z => ?_⟩
  change (Pi.single j z : I → A) i = _
  by_cases he : i = j <;> simp [Pi.single_apply, he]

theorem entry75BertrandRows {I K L : Type} [LinearOrder I] [Fintype I]
    [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L]
    [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L] [CharZero L] [DecidableEq K]
    {W : WeierstrassCurve.Affine K} [W.IsElliptic] [Algebra K ℂ] [IsScalarTower K L ℂ]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (moving : CurvePresentation W L) (P : I → W.Point) (indep : LinearIndependent ℤ P)
    (bertrand : ∃ H : AddSubgroup (I → Point (W.baseChange L)),
      (∃ m : ℕ, 0 < m ∧ m • (fun i => weierstrassBasePoint W L (P i)) ∈ H) ∧
      (H ≠ ⊤ → ∃ c : I → ℤ, c ≠ 0 ∧ ∀ x ∈ H, ∑ i, c i • x i = 0) ∧
      (letI : TopologicalSpace (Point (W.baseChange L)) := ⊥
       ∃ V : Set (adelicTate I (Point (W.baseChange L))), IsOpen V ∧
         ((adelicKummerMap W L P (moving.tower P) (moving.start P) (moving.step P)).range :
           Set (adelicTate I (Point (W.baseChange L)))) = V ∩ {x | ∀ l n, x.val l n ∈ H})) :
    ∃ H : AddSubgroup (I → Point (W.baseChange L)),
      (∃ m : ℕ, 0 < m ∧ m • (fun i => weierstrassBasePoint W L (P i)) ∈ H) ∧
      ∃ maps : AddSubgroup ((I → Point (W.baseChange L)) →+ Point (W.baseChange L)),
        (∀ i, detectorProjection i ∈ maps) ∧
        (∀ f ∈ maps, ∀ i : I, ∃ n : ℤ, ∀ z : Point (W.baseChange L), f (Pi.single i z) = n • z) ∧
        (H ≠ ⊤ → ∃ (D : AddSubgroup (I → Point (W.baseChange L))) (n : ℕ)
          (u : (I → Point (W.baseChange L)) →+ (H × D)), 0 < n ∧
          (∀ (a : H) (b : D), u ((a : I → Point (W.baseChange L)) +
            (b : I → Point (W.baseChange L))) = n • (a,b)) ∧
          ∀ i : I, ((detectorProjection i).comp H.subtype).comp
            ((AddMonoidHom.fst H D).comp u) ∈ maps) ∧
        (letI : TopologicalSpace (Point (W.baseChange L)) := ⊥
         ∃ V : Set (adelicTate I (Point (W.baseChange L))), IsOpen V ∧
           ((adelicKummerMap W L P (moving.tower P) (moving.start P) (moving.step P)).range :
             Set (adelicTate I (Point (W.baseChange L)))) = V ∩ {x | ∀ l n, x.val l n ∈ H}) := by
  obtain ⟨H, multiple, detector, relative⟩ := bertrand
  have hH := curveKummerRowFull (W := W) P indep H multiple detector
  obtain ⟨maps, rowProj, nonCM⟩ := entry75IntegerProjectionRows I (Point (W.baseChange L))
  exact ⟨H, multiple, maps, rowProj, nonCM, fun h => (h hH).elim, relative⟩

#print axioms entry75BertrandRows
end Q484.JointCrystal
