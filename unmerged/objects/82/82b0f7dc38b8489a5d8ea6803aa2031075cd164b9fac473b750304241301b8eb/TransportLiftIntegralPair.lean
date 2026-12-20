import Q484.CrystalFull.TransportReferenceIntegralGlue
import Q484.CrystalFull.TransportSourceOver
import Q484.CrystalFull.TransportMarkedResidue
import Q484.CrystalFull.TransportLiftDoubleActual
import Q484.CrystalFull.LiftShortActionsIntegral
namespace Q484.Crystal
open MvPowerSeries Filter IsLocalRing Q484.CrystalFull
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 18000000

set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
private theorem transport_pair_at_replace {e : ℕ}
    {E D W : WeierstrassCurve.Affine (traceTransportBall K)}
    [E.IsElliptic] [D.IsElliptic] [W.IsElliptic]
    {Q : Matrix (Fin 2) (Fin 2) K}
    {Z : ∀ n : ℕ, Matrix (Fin 2) (Fin 2) (traceTransportBall K ⧸ (Ideal.span {(p:traceTransportBall K)})^(n+1))}
    (h : E = D) (d : TransportSourceAt p e E W Q Z) : TransportSourceAt p e D W Q Z := by
  subst D
  exact d

def test0
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (O : ValuationSubring F)
    [Algebra (ZMod p) (ResidueField O)] [Algebra.IsAlgebraic (ZMod p) (ResidueField O)]
    (ι : F →+* K) (α : O →+* traceTransportBall K)
    (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap O F))
    [IsLocalHom α]
    (T T' : WeierstrassCurve.Affine O) [T.IsElliptic] [T'.IsElliptic]
    (D₂ : WeierstrassCurve (ResidueField O)) [D₂.IsElliptic]
    (ht : T.map (residue O) = D₂) (ht' : T'.map (residue O) = D₂) : Prop :=
    let Z₀ : WeierstrassCurve F := T.map (algebraMap O F)
    let Z₀' : WeierstrassCurve F := T'.map (algebraMap O F)
    ∀ (b : AddMonoid.End Z₀.toAffine.Point) (b' : AddMonoid.End Z₀'.toAffine.Point)
      (P₀ P₀' : Matrix (Fin 2) (Fin 2) F),
      LiftShortAction Z₀ b P₀ → LiftShortAction Z₀' b' P₀' →
        ∃ (_ : DecidableEq Z₀.toAffine.FunctionField) (atlas : TraceAtlas Z₀.toAffine)
          (u : Z₀.toAffine.FunctionField →ₐ[F] Z₀.toAffine.FunctionField)
          (G : Module.End F (transportH1 Z₀)), tracePullEval atlas b u ∧ transportCohomRealizes Z₀ Z₀ u G ∧
        ∃ (_ : DecidableEq Z₀'.toAffine.FunctionField) (atlas' : TraceAtlas Z₀'.toAffine)
          (u' : Z₀'.toAffine.FunctionField →ₐ[F] Z₀'.toAffine.FunctionField)
          (G' : Module.End F (transportH1 Z₀')), tracePullEval atlas' b' u' ∧ transportCohomRealizes Z₀' Z₀' u' G' ∧
      True
#print axioms test0
def test1
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (O : ValuationSubring F)
    [Algebra (ZMod p) (ResidueField O)] [Algebra.IsAlgebraic (ZMod p) (ResidueField O)]
    (ι : F →+* K) (α : O →+* traceTransportBall K)
    (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap O F))
    [IsLocalHom α]
    (T T' : WeierstrassCurve.Affine O) [T.IsElliptic] [T'.IsElliptic]
    (D₂ : WeierstrassCurve (ResidueField O)) [D₂.IsElliptic]
    (ht : T.map (residue O) = D₂) (ht' : T'.map (residue O) = D₂) : Prop :=
    let Z₀ : WeierstrassCurve F := T.map (algebraMap O F)
    let Z₀' : WeierstrassCurve F := T'.map (algebraMap O F)
    ∀ (b : AddMonoid.End Z₀.toAffine.Point) (b' : AddMonoid.End Z₀'.toAffine.Point)
      (P₀ P₀' : Matrix (Fin 2) (Fin 2) F),
      LiftShortAction Z₀ b P₀ → LiftShortAction Z₀' b' P₀' →
        ∃ (_ : DecidableEq Z₀.toAffine.FunctionField) (atlas : TraceAtlas Z₀.toAffine)
          (u : Z₀.toAffine.FunctionField →ₐ[F] Z₀.toAffine.FunctionField)
          (G : Module.End F (transportH1 Z₀)), tracePullEval atlas b u ∧ transportCohomRealizes Z₀ Z₀ u G ∧
        ∃ (_ : DecidableEq Z₀'.toAffine.FunctionField) (atlas' : TraceAtlas Z₀'.toAffine)
          (u' : Z₀'.toAffine.FunctionField →ₐ[F] Z₀'.toAffine.FunctionField)
          (G' : Module.End F (transportH1 Z₀')), tracePullEval atlas' b' u' ∧ transportCohomRealizes Z₀' Z₀' u' G' ∧
      let M := Z₀.toAffine.FunctionField
      let M₂ := Z₀'.toAffine.FunctionField
      letI : Algebra O M := ((algebraMap F M).comp (algebraMap O F)).toAlgebra
      letI : Algebra O M₂ := ((algebraMap F M₂).comp (algebraMap O F)).toAlgebra
      let x := traceGenericX Z₀.toAffine
      let y := traceGenericY Z₀.toAffine
      let x₂ := traceGenericX Z₀'.toAffine
      let y₂ := traceGenericY Z₀'.toAffine
      let P₁ := u x
      let q := u y
      let p₂ := u' x₂
      let q₂ := u' y₂
      let x₃ := traceGenericX D₂.toAffine
      let y₃ := traceGenericY D₂.toAffine
      True
#print axioms test1
def test2
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (O : ValuationSubring F)
    [Algebra (ZMod p) (ResidueField O)] [Algebra.IsAlgebraic (ZMod p) (ResidueField O)]
    (ι : F →+* K) (α : O →+* traceTransportBall K)
    (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap O F))
    [IsLocalHom α]
    (T T' : WeierstrassCurve.Affine O) [T.IsElliptic] [T'.IsElliptic]
    (D₂ : WeierstrassCurve (ResidueField O)) [D₂.IsElliptic]
    (ht : T.map (residue O) = D₂) (ht' : T'.map (residue O) = D₂) : Prop :=
    let Z₀ : WeierstrassCurve F := T.map (algebraMap O F)
    let Z₀' : WeierstrassCurve F := T'.map (algebraMap O F)
    ∀ (b : AddMonoid.End Z₀.toAffine.Point) (b' : AddMonoid.End Z₀'.toAffine.Point)
      (P₀ P₀' : Matrix (Fin 2) (Fin 2) F),
      LiftShortAction Z₀ b P₀ → LiftShortAction Z₀' b' P₀' →
        ∃ (_ : DecidableEq Z₀.toAffine.FunctionField) (atlas : TraceAtlas Z₀.toAffine)
          (u : Z₀.toAffine.FunctionField →ₐ[F] Z₀.toAffine.FunctionField)
          (G : Module.End F (transportH1 Z₀)), tracePullEval atlas b u ∧ transportCohomRealizes Z₀ Z₀ u G ∧
        ∃ (_ : DecidableEq Z₀'.toAffine.FunctionField) (atlas' : TraceAtlas Z₀'.toAffine)
          (u' : Z₀'.toAffine.FunctionField →ₐ[F] Z₀'.toAffine.FunctionField)
          (G' : Module.End F (transportH1 Z₀')), tracePullEval atlas' b' u' ∧ transportCohomRealizes Z₀' Z₀' u' G' ∧
      let M := Z₀.toAffine.FunctionField
      let M₂ := Z₀'.toAffine.FunctionField
      letI : Algebra O M := ((algebraMap F M).comp (algebraMap O F)).toAlgebra
      letI : Algebra O M₂ := ((algebraMap F M₂).comp (algebraMap O F)).toAlgebra
      let x := traceGenericX Z₀.toAffine
      let y := traceGenericY Z₀.toAffine
      let x₂ := traceGenericX Z₀'.toAffine
      let y₂ := traceGenericY Z₀'.toAffine
      let P₁ := u x
      let q := u y
      let p₂ := u' x₂
      let q₂ := u' y₂
      let x₃ := traceGenericX D₂.toAffine
      let y₃ := traceGenericY D₂.toAffine
      ∀ (extra : Finset O) (extra₂ : Finset (ResidueField O))
        (ψ : D₂.toAffine.FunctionField →ₐ[ResidueField O] LaurentSeries (ResidueField O))
        (ox : (ψ x₃).order = -2) (oy : (ψ y₃).order = -3)
    (eq : y₃^2 + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₁*x₃*y₃ + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₃*y₃ =
      x₃^3 + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₂*x₃^2 + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₄*x₃ + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₆)
    (hy : y ≠ 0)
    (hx3 : x ^ 3 = y ^ 2 + algebraMap (↥O) M T.a₁ * x * y + algebraMap (↥O) M T.a₃ * y -
      algebraMap (↥O) M T.a₂ * x ^ 2 - algebraMap (↥O) M T.a₄ * x - algebraMap (↥O) M T.a₆)
    (hy₂ : y₂ ≠ 0)
    (hx4 : x₂ ^ 3 = y₂ ^ 2 + algebraMap (↥O) M₂ T'.a₁ * x₂ * y₂ + algebraMap (↥O) M₂ T'.a₃ * y₂ -
      algebraMap (↥O) M₂ T'.a₂ * x₂ ^ 2 - algebraMap (↥O) M₂ T'.a₄ * x₂ - algebraMap (↥O) M₂ T'.a₆)
    (nq : q ≠ 0) (nq₂ : q₂ ≠ 0),
      True
#print axioms test2
def test3
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (O : ValuationSubring F)
    [Algebra (ZMod p) (ResidueField O)] [Algebra.IsAlgebraic (ZMod p) (ResidueField O)]
    (ι : F →+* K) (α : O →+* traceTransportBall K)
    (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap O F))
    [IsLocalHom α]
    (T T' : WeierstrassCurve.Affine O) [T.IsElliptic] [T'.IsElliptic]
    (D₂ : WeierstrassCurve (ResidueField O)) [D₂.IsElliptic]
    (ht : T.map (residue O) = D₂) (ht' : T'.map (residue O) = D₂) : Prop :=
    let Z₀ : WeierstrassCurve F := T.map (algebraMap O F)
    let Z₀' : WeierstrassCurve F := T'.map (algebraMap O F)
    ∀ (b : AddMonoid.End Z₀.toAffine.Point) (b' : AddMonoid.End Z₀'.toAffine.Point)
      (P₀ P₀' : Matrix (Fin 2) (Fin 2) F),
      LiftShortAction Z₀ b P₀ → LiftShortAction Z₀' b' P₀' →
        ∃ (_ : DecidableEq Z₀.toAffine.FunctionField) (atlas : TraceAtlas Z₀.toAffine)
          (u : Z₀.toAffine.FunctionField →ₐ[F] Z₀.toAffine.FunctionField)
          (G : Module.End F (transportH1 Z₀)), tracePullEval atlas b u ∧ transportCohomRealizes Z₀ Z₀ u G ∧
        ∃ (_ : DecidableEq Z₀'.toAffine.FunctionField) (atlas' : TraceAtlas Z₀'.toAffine)
          (u' : Z₀'.toAffine.FunctionField →ₐ[F] Z₀'.toAffine.FunctionField)
          (G' : Module.End F (transportH1 Z₀')), tracePullEval atlas' b' u' ∧ transportCohomRealizes Z₀' Z₀' u' G' ∧
      let M := Z₀.toAffine.FunctionField
      let M₂ := Z₀'.toAffine.FunctionField
      letI : Algebra O M := ((algebraMap F M).comp (algebraMap O F)).toAlgebra
      letI : Algebra O M₂ := ((algebraMap F M₂).comp (algebraMap O F)).toAlgebra
      let x := traceGenericX Z₀.toAffine
      let y := traceGenericY Z₀.toAffine
      let x₂ := traceGenericX Z₀'.toAffine
      let y₂ := traceGenericY Z₀'.toAffine
      let P₁ := u x
      let q := u y
      let p₂ := u' x₂
      let q₂ := u' y₂
      let x₃ := traceGenericX D₂.toAffine
      let y₃ := traceGenericY D₂.toAffine
      ∀ (extra : Finset O) (extra₂ : Finset (ResidueField O))
        (ψ : D₂.toAffine.FunctionField →ₐ[ResidueField O] LaurentSeries (ResidueField O))
        (ox : (ψ x₃).order = -2) (oy : (ψ y₃).order = -3)
    (eq : y₃^2 + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₁*x₃*y₃ + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₃*y₃ =
      x₃^3 + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₂*x₃^2 + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₄*x₃ + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₆)
    (hy : y ≠ 0)
    (hx3 : x ^ 3 = y ^ 2 + algebraMap (↥O) M T.a₁ * x * y + algebraMap (↥O) M T.a₃ * y -
      algebraMap (↥O) M T.a₂ * x ^ 2 - algebraMap (↥O) M T.a₄ * x - algebraMap (↥O) M T.a₆)
    (hy₂ : y₂ ≠ 0)
    (hx4 : x₂ ^ 3 = y₂ ^ 2 + algebraMap (↥O) M₂ T'.a₁ * x₂ * y₂ + algebraMap (↥O) M₂ T'.a₃ * y₂ -
      algebraMap (↥O) M₂ T'.a₂ * x₂ ^ 2 - algebraMap (↥O) M₂ T'.a₄ * x₂ - algebraMap (↥O) M₂ T'.a₆)
    (nq : q ≠ 0) (nq₂ : q₂ ≠ 0),
    let R := Algebra.adjoin (↥O) ({x,y} : Set M)
    let S := Algebra.adjoin (↥O) ({x/y,y⁻¹} : Set M)
    let Y : R := ⟨y,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    let z : S := ⟨y⁻¹,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    let R₂ := Algebra.adjoin (↥O) ({x₂,y₂} : Set M₂)
    let S₂ := Algebra.adjoin (↥O) ({x₂/y₂,y₂⁻¹} : Set M₂)
    let Y₂ : R₂ := ⟨y₂,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    let z₂ : S₂ := ⟨y₂⁻¹,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
      True
#print axioms test3
def test4
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (O : ValuationSubring F)
    [Algebra (ZMod p) (ResidueField O)] [Algebra.IsAlgebraic (ZMod p) (ResidueField O)]
    (ι : F →+* K) (α : O →+* traceTransportBall K)
    (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap O F))
    [IsLocalHom α]
    (T T' : WeierstrassCurve.Affine O) [T.IsElliptic] [T'.IsElliptic]
    (D₂ : WeierstrassCurve (ResidueField O)) [D₂.IsElliptic]
    (ht : T.map (residue O) = D₂) (ht' : T'.map (residue O) = D₂) : Prop :=
    let Z₀ : WeierstrassCurve F := T.map (algebraMap O F)
    let Z₀' : WeierstrassCurve F := T'.map (algebraMap O F)
    ∀ (b : AddMonoid.End Z₀.toAffine.Point) (b' : AddMonoid.End Z₀'.toAffine.Point)
      (P₀ P₀' : Matrix (Fin 2) (Fin 2) F),
      LiftShortAction Z₀ b P₀ → LiftShortAction Z₀' b' P₀' →
        ∃ (_ : DecidableEq Z₀.toAffine.FunctionField) (atlas : TraceAtlas Z₀.toAffine)
          (u : Z₀.toAffine.FunctionField →ₐ[F] Z₀.toAffine.FunctionField)
          (G : Module.End F (transportH1 Z₀)), tracePullEval atlas b u ∧ transportCohomRealizes Z₀ Z₀ u G ∧
        ∃ (_ : DecidableEq Z₀'.toAffine.FunctionField) (atlas' : TraceAtlas Z₀'.toAffine)
          (u' : Z₀'.toAffine.FunctionField →ₐ[F] Z₀'.toAffine.FunctionField)
          (G' : Module.End F (transportH1 Z₀')), tracePullEval atlas' b' u' ∧ transportCohomRealizes Z₀' Z₀' u' G' ∧
      let M := Z₀.toAffine.FunctionField
      let M₂ := Z₀'.toAffine.FunctionField
      letI : Algebra O M := ((algebraMap F M).comp (algebraMap O F)).toAlgebra
      letI : Algebra O M₂ := ((algebraMap F M₂).comp (algebraMap O F)).toAlgebra
      let x := traceGenericX Z₀.toAffine
      let y := traceGenericY Z₀.toAffine
      let x₂ := traceGenericX Z₀'.toAffine
      let y₂ := traceGenericY Z₀'.toAffine
      let P₁ := u x
      let q := u y
      let p₂ := u' x₂
      let q₂ := u' y₂
      let x₃ := traceGenericX D₂.toAffine
      let y₃ := traceGenericY D₂.toAffine
      ∀ (extra : Finset O) (extra₂ : Finset (ResidueField O))
        (ψ : D₂.toAffine.FunctionField →ₐ[ResidueField O] LaurentSeries (ResidueField O))
        (ox : (ψ x₃).order = -2) (oy : (ψ y₃).order = -3)
    (eq : y₃^2 + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₁*x₃*y₃ + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₃*y₃ =
      x₃^3 + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₂*x₃^2 + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₄*x₃ + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₆)
    (hy : y ≠ 0)
    (hx3 : x ^ 3 = y ^ 2 + algebraMap (↥O) M T.a₁ * x * y + algebraMap (↥O) M T.a₃ * y -
      algebraMap (↥O) M T.a₂ * x ^ 2 - algebraMap (↥O) M T.a₄ * x - algebraMap (↥O) M T.a₆)
    (hy₂ : y₂ ≠ 0)
    (hx4 : x₂ ^ 3 = y₂ ^ 2 + algebraMap (↥O) M₂ T'.a₁ * x₂ * y₂ + algebraMap (↥O) M₂ T'.a₃ * y₂ -
      algebraMap (↥O) M₂ T'.a₂ * x₂ ^ 2 - algebraMap (↥O) M₂ T'.a₄ * x₂ - algebraMap (↥O) M₂ T'.a₆)
    (nq : q ≠ 0) (nq₂ : q₂ ≠ 0),
    let R := Algebra.adjoin (↥O) ({x,y} : Set M)
    let S := Algebra.adjoin (↥O) ({x/y,y⁻¹} : Set M)
    let Y : R := ⟨y,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    let z : S := ⟨y⁻¹,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    let R₂ := Algebra.adjoin (↥O) ({x₂,y₂} : Set M₂)
    let S₂ := Algebra.adjoin (↥O) ({x₂/y₂,y₂⁻¹} : Set M₂)
    let Y₂ : R₂ := ⟨y₂,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    let z₂ : S₂ := ⟨y₂⁻¹,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    ∀ (f : R →+* Algebra.adjoin (ResidueField O) ({x₃,y₃} : Set D₂.toAffine.FunctionField))
      (g : S →+* Algebra.adjoin (ResidueField O) ({x₃/y₃,y₃⁻¹} : Set D₂.toAffine.FunctionField)),
    Function.Surjective f → RingHom.ker f ≤ Ideal.map (algebraMap (↥O) R) (IsLocalRing.maximalIdeal (↥O)) →
    (f Y : D₂.toAffine.FunctionField) = y₃ → (g z : D₂.toAffine.FunctionField) = y₃⁻¹ → Function.Surjective g →
    (∀ (n : ℕ) (a : R) (b : S), (a:M) = y^n*(b:M) → (f a : D₂.toAffine.FunctionField) = y₃^n*(g b : D₂.toAffine.FunctionField)) →
    ∀ (f₂ : R₂ →+* Algebra.adjoin (ResidueField O) ({x₃,y₃} : Set D₂.toAffine.FunctionField))
      (g₂ : S₂ →+* Algebra.adjoin (ResidueField O) ({x₃/y₃,y₃⁻¹} : Set D₂.toAffine.FunctionField)),
    Function.Surjective f₂ → RingHom.ker f₂ ≤ Ideal.map (algebraMap (↥O) R₂) (IsLocalRing.maximalIdeal (↥O)) →
    (f₂ Y₂ : D₂.toAffine.FunctionField) = y₃ → (g₂ z₂ : D₂.toAffine.FunctionField) = y₃⁻¹ → Function.Surjective g₂ →
    (∀ (n : ℕ) (a : R₂) (b₂ : S₂), (a:M₂) = y₂^n*(b₂:M₂) → (f₂ a : D₂.toAffine.FunctionField) = y₃^n*(g₂ b₂ : D₂.toAffine.FunctionField)) →
      True
#print axioms test4
def test5
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (O : ValuationSubring F)
    [Algebra (ZMod p) (ResidueField O)] [Algebra.IsAlgebraic (ZMod p) (ResidueField O)]
    (ι : F →+* K) (α : O →+* traceTransportBall K)
    (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap O F))
    [IsLocalHom α]
    (T T' : WeierstrassCurve.Affine O) [T.IsElliptic] [T'.IsElliptic]
    (D₂ : WeierstrassCurve (ResidueField O)) [D₂.IsElliptic]
    (ht : T.map (residue O) = D₂) (ht' : T'.map (residue O) = D₂) : Prop :=
    let Z₀ : WeierstrassCurve F := T.map (algebraMap O F)
    let Z₀' : WeierstrassCurve F := T'.map (algebraMap O F)
    ∀ (b : AddMonoid.End Z₀.toAffine.Point) (b' : AddMonoid.End Z₀'.toAffine.Point)
      (P₀ P₀' : Matrix (Fin 2) (Fin 2) F),
      LiftShortAction Z₀ b P₀ → LiftShortAction Z₀' b' P₀' →
        ∃ (_ : DecidableEq Z₀.toAffine.FunctionField) (atlas : TraceAtlas Z₀.toAffine)
          (u : Z₀.toAffine.FunctionField →ₐ[F] Z₀.toAffine.FunctionField)
          (G : Module.End F (transportH1 Z₀)), tracePullEval atlas b u ∧ transportCohomRealizes Z₀ Z₀ u G ∧
        ∃ (_ : DecidableEq Z₀'.toAffine.FunctionField) (atlas' : TraceAtlas Z₀'.toAffine)
          (u' : Z₀'.toAffine.FunctionField →ₐ[F] Z₀'.toAffine.FunctionField)
          (G' : Module.End F (transportH1 Z₀')), tracePullEval atlas' b' u' ∧ transportCohomRealizes Z₀' Z₀' u' G' ∧
      let M := Z₀.toAffine.FunctionField
      let M₂ := Z₀'.toAffine.FunctionField
      letI : Algebra O M := ((algebraMap F M).comp (algebraMap O F)).toAlgebra
      letI : Algebra O M₂ := ((algebraMap F M₂).comp (algebraMap O F)).toAlgebra
      let x := traceGenericX Z₀.toAffine
      let y := traceGenericY Z₀.toAffine
      let x₂ := traceGenericX Z₀'.toAffine
      let y₂ := traceGenericY Z₀'.toAffine
      let P₁ := u x
      let q := u y
      let p₂ := u' x₂
      let q₂ := u' y₂
      let x₃ := traceGenericX D₂.toAffine
      let y₃ := traceGenericY D₂.toAffine
      ∀ (extra : Finset O) (extra₂ : Finset (ResidueField O))
        (ψ : D₂.toAffine.FunctionField →ₐ[ResidueField O] LaurentSeries (ResidueField O))
        (ox : (ψ x₃).order = -2) (oy : (ψ y₃).order = -3)
    (eq : y₃^2 + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₁*x₃*y₃ + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₃*y₃ =
      x₃^3 + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₂*x₃^2 + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₄*x₃ + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₆)
    (hy : y ≠ 0)
    (hx3 : x ^ 3 = y ^ 2 + algebraMap (↥O) M T.a₁ * x * y + algebraMap (↥O) M T.a₃ * y -
      algebraMap (↥O) M T.a₂ * x ^ 2 - algebraMap (↥O) M T.a₄ * x - algebraMap (↥O) M T.a₆)
    (hy₂ : y₂ ≠ 0)
    (hx4 : x₂ ^ 3 = y₂ ^ 2 + algebraMap (↥O) M₂ T'.a₁ * x₂ * y₂ + algebraMap (↥O) M₂ T'.a₃ * y₂ -
      algebraMap (↥O) M₂ T'.a₂ * x₂ ^ 2 - algebraMap (↥O) M₂ T'.a₄ * x₂ - algebraMap (↥O) M₂ T'.a₆)
    (nq : q ≠ 0) (nq₂ : q₂ ≠ 0),
    let R := Algebra.adjoin (↥O) ({x,y} : Set M)
    let S := Algebra.adjoin (↥O) ({x/y,y⁻¹} : Set M)
    let Y : R := ⟨y,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    let z : S := ⟨y⁻¹,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    let R₂ := Algebra.adjoin (↥O) ({x₂,y₂} : Set M₂)
    let S₂ := Algebra.adjoin (↥O) ({x₂/y₂,y₂⁻¹} : Set M₂)
    let Y₂ : R₂ := ⟨y₂,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    let z₂ : S₂ := ⟨y₂⁻¹,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    ∀ (f : R →+* Algebra.adjoin (ResidueField O) ({x₃,y₃} : Set D₂.toAffine.FunctionField))
      (g : S →+* Algebra.adjoin (ResidueField O) ({x₃/y₃,y₃⁻¹} : Set D₂.toAffine.FunctionField)),
    Function.Surjective f → RingHom.ker f ≤ Ideal.map (algebraMap (↥O) R) (IsLocalRing.maximalIdeal (↥O)) →
    (f Y : D₂.toAffine.FunctionField) = y₃ → (g z : D₂.toAffine.FunctionField) = y₃⁻¹ → Function.Surjective g →
    (∀ (n : ℕ) (a : R) (b : S), (a:M) = y^n*(b:M) → (f a : D₂.toAffine.FunctionField) = y₃^n*(g b : D₂.toAffine.FunctionField)) →
    ∀ (f₂ : R₂ →+* Algebra.adjoin (ResidueField O) ({x₃,y₃} : Set D₂.toAffine.FunctionField))
      (g₂ : S₂ →+* Algebra.adjoin (ResidueField O) ({x₃/y₃,y₃⁻¹} : Set D₂.toAffine.FunctionField)),
    Function.Surjective f₂ → RingHom.ker f₂ ≤ Ideal.map (algebraMap (↥O) R₂) (IsLocalRing.maximalIdeal (↥O)) →
    (f₂ Y₂ : D₂.toAffine.FunctionField) = y₃ → (g₂ z₂ : D₂.toAffine.FunctionField) = y₃⁻¹ → Function.Surjective g₂ →
    (∀ (n : ℕ) (a : R₂) (b₂ : S₂), (a:M₂) = y₂^n*(b₂:M₂) → (f₂ a : D₂.toAffine.FunctionField) = y₃^n*(g₂ b₂ : D₂.toAffine.FunctionField)) →
    let j := (Algebra.adjoin (ResidueField O) ({x₃,y₃} : Set D₂.toAffine.FunctionField)).val.toRingHom
    ∀ (t : D₂.toAffine.FunctionField), TransportAt (j.comp f) q t → TransportAt (j.comp f₂) q₂ t →
    (∃ d e : R, d.val+y*e.val = 1 ∧ d.val*P₁ ∈ R ∧ d.val*q ∈ R ∧
      e.val*(P₁/q) ∈ R ∧ e.val*q⁻¹ ∈ R) →
    (∃ v : S, (1+v.val*y⁻¹)*(P₁/q) ∈ S ∧ (1+v.val*y⁻¹)*q⁻¹ ∈ S) →
    (∃ d e : R₂, d.val+y₂*e.val = 1 ∧ d.val*p₂ ∈ R₂ ∧ d.val*q₂ ∈ R₂ ∧
      e.val*(p₂/q₂) ∈ R₂ ∧ e.val*q₂⁻¹ ∈ R₂) →
    (∃ v : S₂, (1+v.val*y₂⁻¹)*(p₂/q₂) ∈ S₂ ∧ (1+v.val*y₂⁻¹)*q₂⁻¹ ∈ S₂) →
      True
#print axioms test5
def test6
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (O : ValuationSubring F)
    [Algebra (ZMod p) (ResidueField O)] [Algebra.IsAlgebraic (ZMod p) (ResidueField O)]
    (ι : F →+* K) (α : O →+* traceTransportBall K)
    (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap O F))
    [IsLocalHom α]
    (T T' : WeierstrassCurve.Affine O) [T.IsElliptic] [T'.IsElliptic]
    (D₂ : WeierstrassCurve (ResidueField O)) [D₂.IsElliptic]
    (ht : T.map (residue O) = D₂) (ht' : T'.map (residue O) = D₂) : Prop :=
    let Z₀ : WeierstrassCurve F := T.map (algebraMap O F)
    let Z₀' : WeierstrassCurve F := T'.map (algebraMap O F)
    ∀ (b : AddMonoid.End Z₀.toAffine.Point) (b' : AddMonoid.End Z₀'.toAffine.Point)
      (P₀ P₀' : Matrix (Fin 2) (Fin 2) F),
      LiftShortAction Z₀ b P₀ → LiftShortAction Z₀' b' P₀' →
        ∃ (_ : DecidableEq Z₀.toAffine.FunctionField) (atlas : TraceAtlas Z₀.toAffine)
          (u : Z₀.toAffine.FunctionField →ₐ[F] Z₀.toAffine.FunctionField)
          (G : Module.End F (transportH1 Z₀)), tracePullEval atlas b u ∧ transportCohomRealizes Z₀ Z₀ u G ∧
        ∃ (_ : DecidableEq Z₀'.toAffine.FunctionField) (atlas' : TraceAtlas Z₀'.toAffine)
          (u' : Z₀'.toAffine.FunctionField →ₐ[F] Z₀'.toAffine.FunctionField)
          (G' : Module.End F (transportH1 Z₀')), tracePullEval atlas' b' u' ∧ transportCohomRealizes Z₀' Z₀' u' G' ∧
      let M := Z₀.toAffine.FunctionField
      let M₂ := Z₀'.toAffine.FunctionField
      letI : Algebra O M := ((algebraMap F M).comp (algebraMap O F)).toAlgebra
      letI : Algebra O M₂ := ((algebraMap F M₂).comp (algebraMap O F)).toAlgebra
      let x := traceGenericX Z₀.toAffine
      let y := traceGenericY Z₀.toAffine
      let x₂ := traceGenericX Z₀'.toAffine
      let y₂ := traceGenericY Z₀'.toAffine
      let P₁ := u x
      let q := u y
      let p₂ := u' x₂
      let q₂ := u' y₂
      let x₃ := traceGenericX D₂.toAffine
      let y₃ := traceGenericY D₂.toAffine
      ∀ (extra : Finset O) (extra₂ : Finset (ResidueField O))
        (ψ : D₂.toAffine.FunctionField →ₐ[ResidueField O] LaurentSeries (ResidueField O))
        (ox : (ψ x₃).order = -2) (oy : (ψ y₃).order = -3)
    (eq : y₃^2 + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₁*x₃*y₃ + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₃*y₃ =
      x₃^3 + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₂*x₃^2 + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₄*x₃ + algebraMap (ResidueField O) D₂.toAffine.FunctionField D₂.a₆)
    (hy : y ≠ 0)
    (hx3 : x ^ 3 = y ^ 2 + algebraMap (↥O) M T.a₁ * x * y + algebraMap (↥O) M T.a₃ * y -
      algebraMap (↥O) M T.a₂ * x ^ 2 - algebraMap (↥O) M T.a₄ * x - algebraMap (↥O) M T.a₆)
    (hy₂ : y₂ ≠ 0)
    (hx4 : x₂ ^ 3 = y₂ ^ 2 + algebraMap (↥O) M₂ T'.a₁ * x₂ * y₂ + algebraMap (↥O) M₂ T'.a₃ * y₂ -
      algebraMap (↥O) M₂ T'.a₂ * x₂ ^ 2 - algebraMap (↥O) M₂ T'.a₄ * x₂ - algebraMap (↥O) M₂ T'.a₆)
    (nq : q ≠ 0) (nq₂ : q₂ ≠ 0),
    let R := Algebra.adjoin (↥O) ({x,y} : Set M)
    let S := Algebra.adjoin (↥O) ({x/y,y⁻¹} : Set M)
    let Y : R := ⟨y,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    let z : S := ⟨y⁻¹,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    let R₂ := Algebra.adjoin (↥O) ({x₂,y₂} : Set M₂)
    let S₂ := Algebra.adjoin (↥O) ({x₂/y₂,y₂⁻¹} : Set M₂)
    let Y₂ : R₂ := ⟨y₂,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    let z₂ : S₂ := ⟨y₂⁻¹,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    ∀ (f : R →+* Algebra.adjoin (ResidueField O) ({x₃,y₃} : Set D₂.toAffine.FunctionField))
      (g : S →+* Algebra.adjoin (ResidueField O) ({x₃/y₃,y₃⁻¹} : Set D₂.toAffine.FunctionField)),
    Function.Surjective f → RingHom.ker f ≤ Ideal.map (algebraMap (↥O) R) (IsLocalRing.maximalIdeal (↥O)) →
    (f Y : D₂.toAffine.FunctionField) = y₃ → (g z : D₂.toAffine.FunctionField) = y₃⁻¹ → Function.Surjective g →
    (∀ (n : ℕ) (a : R) (b : S), (a:M) = y^n*(b:M) → (f a : D₂.toAffine.FunctionField) = y₃^n*(g b : D₂.toAffine.FunctionField)) →
    ∀ (f₂ : R₂ →+* Algebra.adjoin (ResidueField O) ({x₃,y₃} : Set D₂.toAffine.FunctionField))
      (g₂ : S₂ →+* Algebra.adjoin (ResidueField O) ({x₃/y₃,y₃⁻¹} : Set D₂.toAffine.FunctionField)),
    Function.Surjective f₂ → RingHom.ker f₂ ≤ Ideal.map (algebraMap (↥O) R₂) (IsLocalRing.maximalIdeal (↥O)) →
    (f₂ Y₂ : D₂.toAffine.FunctionField) = y₃ → (g₂ z₂ : D₂.toAffine.FunctionField) = y₃⁻¹ → Function.Surjective g₂ →
    (∀ (n : ℕ) (a : R₂) (b₂ : S₂), (a:M₂) = y₂^n*(b₂:M₂) → (f₂ a : D₂.toAffine.FunctionField) = y₃^n*(g₂ b₂ : D₂.toAffine.FunctionField)) →
    let j := (Algebra.adjoin (ResidueField O) ({x₃,y₃} : Set D₂.toAffine.FunctionField)).val.toRingHom
    ∀ (t : D₂.toAffine.FunctionField), TransportAt (j.comp f) q t → TransportAt (j.comp f₂) q₂ t →
    (∃ d e : R, d.val+y*e.val = 1 ∧ d.val*P₁ ∈ R ∧ d.val*q ∈ R ∧
      e.val*(P₁/q) ∈ R ∧ e.val*q⁻¹ ∈ R) →
    (∃ v : S, (1+v.val*y⁻¹)*(P₁/q) ∈ S ∧ (1+v.val*y⁻¹)*q⁻¹ ∈ S) →
    (∃ d e : R₂, d.val+y₂*e.val = 1 ∧ d.val*p₂ ∈ R₂ ∧ d.val*q₂ ∈ R₂ ∧
      e.val*(p₂/q₂) ∈ R₂ ∧ e.val*q₂⁻¹ ∈ R₂) →
    (∃ v : S₂, (1+v.val*y₂⁻¹)*(p₂/q₂) ∈ S₂ ∧ (1+v.val*y₂⁻¹)*q₂⁻¹ ∈ S₂) →
    ∃ (d : R) (d₂ : R₂) (b : S) (b₂ : S₂) (e : R) (e₂ : R₂) (m : ℕ),
      f d = f₂ d₂ ∧ f d ≠ 0 ∧ g b = g₂ b₂ ∧ f e = f₂ e₂ ∧
      ∃ k₀ : Subfield (ResidueField (traceTransportBall K)), Finite k₀ ∧
        Function.Surjective (transportPreimageMap ((ResidueField.map α).comp (residue O)) k₀) ∧
        (∀ z ∈ extra₂, ResidueField.map α z ∈ k₀) ∧
        (∀ l, ResidueField.map α (jetModelCoeffs D₂ l) ∈ k₀) ∧
        let S := transportPreimage ((ResidueField.map α).comp (residue O)) k₀
        (∀ z ∈ extra, z ∈ S) ∧
      True
#print axioms test6
end Q484.Crystal
