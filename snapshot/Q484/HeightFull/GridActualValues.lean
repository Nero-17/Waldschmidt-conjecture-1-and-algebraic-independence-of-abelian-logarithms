import Q484.HeightFull.GridAllValues
import Q484.HeightFull.GridMarkedDivision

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

local notation "G" => Multiplicative (Fin n → ZMod N)

theorem gridActualValues (E : EllipticChart Lab)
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
    (ok : G → Prop) (Q : G → Idx → Pt) (x : G → ∀ i j, D.Point (P i j))
    (B : G → Idx → L)
    {T : Type} [AddCommGroup T] (expV : (ℂ × ℂ) →+ T)
    (sectionV : Point ((W.baseChange L).baseChange ℂ) → T) (inc : ℂ →+ T)
    (vertical : ∀ a, expV (0,a) = 0 → a = 0)
    (period : ∀ v, expV (Λ v,quasi v) = 0)
    (chart : ∀ a b, u a ≠ 0 → expV (a,b + E.ζ a) = sectionV (u a) + inc b)
    (Y : Idx → T) (tors : G → Idx → T) (division : ∀ i, N • Y (.inl i) = expV (z i,t i))
    (torsion : ∀ y i, N • tors y i = 0)
    (data : ∀ y : G, ok y →
      let m := (columnSplit I N (y.toAdd ∘ f)).1.1.val
      let k := gridPeriodCount I m
      let a := gridPeriodLift f y.toAdd
      let Z := fun i => ((k i : ℂ) * Sum.elim z (fun _ => 0) i + Λ (a i)) / N
      let V := D.coordinates (complexPointEmbedding W L) u E.S log law realize h exactness
      (∀ i, Q y i ≠ 0) ∧ (∀ i j, Q y i ≠ P i j ∧ Q y i ≠ -P i j) ∧
      (∀ i, u (Z i) = complexPointEmbedding W L (Q y i)) ∧
      (∀ i : I, ∀ j : upperMarks i,
        V.value (P (.inl i) j) (x y (.inl i) j) (Z (.inl i)) (E.q (.inl i) j) =
          V.value (P (.inl i) j) (x₀ (.inl i) j) (z i / N) (E.q (.inl i) j) ^ m *
            Complex.exp (-(quasi (a (.inl i)) * w (.inl i) j) +
              (((columnSplit I N (y.toAdd ∘ f)).1.2.2 ⟨(i,j.val),j.property⟩).val : ℂ) *
                (2 * Real.pi * Complex.I / N)))) :
    let A := periodForms ((modeColumns I).trans f)
      (fullPeriods f (twistPeriods Λ quasi) (twistLiftColumns z t) γ) (columnFlip ∘ f.symm)
    (∀ y : G, ok y → ∀ i,
      sectionV (complexPointEmbedding W L (Q y i)) + inc (algebraMap L ℂ (B y i)) =
      gridPeriodCount I (columnSplit I N (y.toAdd ∘ f)).1.1.val i • Y i + tors y i) →
    ∀ y, ok y → GridValues (algebraMap L ℂ)
      (gridPhysical W (columnSplit I N (y.toAdd ∘ f)).1.1.val N (Q y) P (B y)
        (fun i j => ((x y i j).value.toMul : L))) A E
      (fun j => (gridPoint (residuePoint y.toAdd) j : ℂ)) := by
  intro A orbit y hy
  obtain ⟨B₀,hB⟩ := gridAllValues W E f z t γ d u aff zeroes h₁ h₂ h₃ h exactness inj R b P
    eqR nz base hp marks hs D log law realize x₀ w hw hb ok Q x data
  refine gridMarkedSecond W E f z t γ Λ quasi y.toAdd (Q y) P
    (fun i j => ((x y i j).value.toMul : L)) (B y) expV u sectionV inc vertical period chart
    zeroes ⟨B₀ y,hB y hy⟩ ?_
  refine gridMarkedDivision f z t γ Λ quasi y.toAdd (B y) expV u sectionV inc Y
    (tors y) division (torsion y) ?_
  intro i
  have hz := ((gridPeriodLog f Λ quasi z t γ y.toAdd).2 0 0).1 i
  have hp₀ := (data y hy).2.2.1 i
  have hu := (congrArg u ((eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne N))).mpr
    ((mul_comm _ _).trans hz))).trans hp₀
  exact (congrArg (fun v => sectionV v + inc (algebraMap L ℂ (B y i))) hu).trans (orbit y hy i)
#print axioms gridActualValues
end
end Q484.Height.MarkedProjection
