import Q484.HeightFull.GridOrbitValues
import Q484.HeightFull.GridPeriodLog
import Q484.HeightFull.GridPeriodCenter

namespace Q484.Height.MarkedProjection
open Q484.HeightGrid WeierstrassCurve.Affine SigmaPeriods Q484.Crystal Q484.Mixed ComplexFactor Q484.FourierCut
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    (W : WeierstrassCurve.Affine K)
    {I : Type} [LinearOrder I] {n N : ℕ} [NeZero N]
local notation "Pt" => Point (W.baseChange L)
local notation "Idx" => (I ⊕ (Bool × Fin 2))
local notation "Lab" => Labels (upperMarks (I := I))

theorem gridPeriodValues (E : EllipticChart Lab)
    (f : Col I (PairIndex I) ≃ Fin n) (z t : I → ℂ) (γ : PairIndex I → ℂ)
    {g : ℂ → ℂ} (d : SlopeDisc E.S g E.X E.Y E.ζ ⊤)
    (u : ℂ →+ Point ((W.baseChange L).baseChange ℂ))
    (aff : ∀ w, E.S w ≠ 0 → ∃ he, u w = Point.some (E.X w) (E.Y w/2) he)
    (zeroes : ∀ w, E.S w = 0 ↔ u w = 0)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods E.S Λ quasi)
    (exactness : ∀ w, u w = 0 ↔ ∃ a, Λ a = w) (inj : Function.Injective Λ)
    (R : I → Pt) (b : I → L) (P : ∀ i, Lab i → Pt)
    (eqR : ∀ i, u (z i) = complexPointEmbedding W L (R i))
    (nz : ∀ i, E.S (z i) ≠ 0)
    (base : ∀ i, algebraMap L ℂ (b i) = t i - E.ζ (z i))
    (hp : ∀ i j, u (E.q i j) = complexPointEmbedding W L (P i j))
    (marks : ∀ i j, P i j ≠ 0)
    (hs : ∀ i j, E.s i j = -2 * E.X (E.q i j) / E.Y (E.q i j))
    (D : SigmaExtension (Point (W.baseChange L)) L)
    (log : Pt → ℂ) (law : ∀ a, u (log a) = complexPointEmbedding W L a)
    (realize : ∀ a b c, algebraMap L ℂ ((D.μ a b c).toMul : L) =
      sigmaMultiply E.S (log a) (log b) (log c))
    (x₀ : ∀ i j, D.Point (P i j)) (w : ∀ i, Lab i → ℂ)
    (hw : ∀ i j, E.q i j = N • w i j)
    (hb : ∀ i : I, ∀ j : upperMarks i, (D.coordinates (complexPointEmbedding W L) u E.S log law realize h exactness).value
        (P (.inl i) j) (x₀ (.inl i) j) (z i / N) (E.q (.inl i) j) =
          Complex.exp (centerExtend γ (.inl i) j / N - t i / N * E.q (.inl i) j))
    (y : Fin n → ZMod N) (Q : Idx → Pt) (x : ∀ i j, D.Point (P i j))
    (good : ∀ i, Q i ≠ 0) (del : ∀ i j, Q i ≠ P i j ∧ Q i ≠ -P i j) :
    let m := (columnSplit I N (y ∘ f)).1.1.val
    let k := gridPeriodCount I m
    let a := gridPeriodLift f y
    let Z := fun i => ((k i : ℂ) * Sum.elim z (fun _ => 0) i + Λ (a i)) / N
    let A := periodForms ((modeColumns I).trans f)
      (fullPeriods f (twistPeriods Λ quasi) (twistLiftColumns z t) γ) (columnFlip ∘ f.symm)
    let p := fun j => (gridPoint (residuePoint y) j : ℂ)
    let V := D.coordinates (complexPointEmbedding W L) u E.S log law realize h exactness
    (∀ i, u (Z i) = complexPointEmbedding W L (Q i)) →
    (∀ i : I, ∀ j : upperMarks i,
      V.value (P (.inl i) j) (x (.inl i) j) (Z (.inl i)) (E.q (.inl i) j) =
        V.value (P (.inl i) j) (x₀ (.inl i) j) (z i / N) (E.q (.inl i) j) ^ m *
          Complex.exp (-(quasi (a (.inl i)) * w (.inl i) j) +
            centerExtend (fun r => modeTau * (-(↑(y (f (.center r))).val : ℂ)) / N) (.inl i) j)) →
    ∃ B : Idx → L, GridValues (algebraMap L ℂ)
      (gridPhysical W m N Q P B (fun i j => ((x i j).value.toMul : L))) A E p := by
  intro m k a Z A p V hq ho
  obtain ⟨hx,ht⟩ := gridPeriodLog f Λ quasi z t γ y
  have hz (i : Idx) : A.z i p = Z i := by
    apply (eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne N) : (N:ℂ) ≠ 0)).mpr
    rw [mul_comm]
    exact (ht (fun _ => 0) (fun _ => 0)).1 i
  have eq (i : Idx) : u (A.z i p) = complexPointEmbedding W L (Q i) := by
    rw [hz]; exact hq i
  let z' := fun j => A.z (.inr j) p
  let t' := fun j => E.ζ (z' j)
  obtain ⟨ez,et⟩ := ht z' t'
  refine gridOrbitValues W E A p d u aff zeroes m N Q P hx eq hp good marks del
    h₁ h₂ h₃ h exactness inj (NeZero.pos N) (Sum.elim R (fun j => Q (.inr j)))
    (Sum.elim z z') (Sum.elim t t') (Sum.elim b (fun _ => 0)) k a ?_ ?_ ?_ ez et hs
    D log law realize x x₀ w (centerExtend (fun r => modeTau * (-(↑(y (f (.center r))).val : ℂ)) / N))
    (fun i j => centerExtend γ i j / N) hw ?_ ?_ ?_
  · rintro (i|i)
    · exact eqR i
    · exact eq (.inr i)
  · rintro (i|i)
    · exact nz i
    · exact (gridAffineXY W u aff zeroes _ _ (eq (.inr i)) (good (.inr i))).1
  · rintro (i|i)
    · exact base i
    · change algebraMap L ℂ 0 = t' i - E.ζ (z' i)
      rw [map_zero,show t' i = E.ζ (z' i) from rfl,sub_self]
  · rintro (i|i) j
    · exact gridPeriodCenter f (twistPeriods Λ quasi) (twistLiftColumns z t) γ y (.inl i) j
    · exact Empty.elim j
  · rintro (i|i) j
    · exact hb i j
    · exact Empty.elim j
  · rintro (i|i) j
    · rw [hz]
      exact ho i j
    · exact Empty.elim j

#print axioms gridPeriodValues
end
end Q484.Height.MarkedProjection
