import JActual39GraphPresentation
import JActual39Arrow
import Mathlib.Algebra.Algebra.Hom.Rat
/- Q484 §10.3, lines 4144–4146, coding step only. The inputs A and x supply
   the chart and overlap presentations via actual39_present_operations.
   Each Lift records the kernel condition for its decoded code. For i,j,k
   the two maps to j define the triple overlap. Their substitutions agree
   modulo the kernel for every presentation there. No rank formula is used. -/

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits MvPolynomial
open Q484.Geometry Q484.Main Q484.Rank
open scoped Classical CategoryTheory.MonObj
namespace Q484.Recovery122
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

structure Chart (X : Scheme.{0}) where
  V : Type
  eval : MvPolynomial V ℚ →+* Γ(X, ⊤)
  onto : Function.Surjective eval

def FiniteChart {X : Scheme.{0}} (D : Chart X) : Prop :=
  Finite D.V ∧ ∃ r : Finset (MvPolynomial D.V ℚ),
    Ideal.span (Set.range (fun i : ↥r => actual39_unpack (actual39_pack i.val))) =
      RingHom.ker D.eval

theorem chartOf {X : Scheme.{0}} {f : X ⟶ Spec (.of ℚ)}
    (h : actual39_presented X f) : ∃ D : Chart X, FiniteChart D := by
  obtain ⟨a,_,s,φ,hφ,r,hr⟩ := h
  letI := a.hom.toAlgebra
  exact ⟨⟨↥s,φ.toRingHom,hφ⟩, inferInstanceAs (Finite ↥s),r,hr⟩

variable {X Y Z W : Scheme.{0}}

def subst122 {σ τ : Type} (c : σ → Actual39Polynomial τ) :
    MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial τ ℚ :=
  aeval (fun i => actual39_unpack (c i))

structure Lift (D : Chart X) (E : Chart Y) (p : Y ⟶ X) where
  code : D.V → Actual39Polynomial E.V
  acts : ∀ P, E.eval (subst122 code P) = p.appTop.hom (D.eval P)
  preserves : ∀ P, P ∈ RingHom.ker D.eval → subst122 code P ∈ RingHom.ker E.eval

theorem liftOf (D : Chart X) (E : Chart Y) (p : Y ⟶ X) : Nonempty (Lift D E p) := by
  letI := (D.eval.comp (MvPolynomial.C : ℚ →+* MvPolynomial D.V ℚ)).toAlgebra
  letI := (E.eval.comp (MvPolynomial.C : ℚ →+* MvPolynomial E.V ℚ)).toAlgebra
  obtain ⟨c,h,k⟩ := actual39_arrow D.eval.toRatAlgHom E.eval.toRatAlgHom
    p.appTop.hom.toRatAlgHom E.onto
  exact ⟨⟨c,fun P => DFunLike.congr_fun h P,k⟩⟩

theorem chartAlong (E : Chart Y) (p : W ⟶ Y) : Nonempty (Chart W) := by
  letI := (p.appTop.hom.comp (E.eval.comp
    (MvPolynomial.C : ℚ →+* MvPolynomial E.V ℚ))).toAlgebra
  let φ : MvPolynomial Γ(W, ⊤) ℚ →ₐ[ℚ] Γ(W, ⊤) := aeval id
  refine ⟨⟨Γ(W, ⊤),φ.toRingHom,fun x => ⟨MvPolynomial.X x,?_⟩⟩⟩
  change φ (MvPolynomial.X x) = x
  simp [φ]

def Compatible {D : Chart X} {E : Chart Y} {F : Chart Z}
    {p : Y ⟶ X} {q : Z ⟶ X} (a : Lift D E p) (b : Lift D F q) : Prop :=
  Nonempty (Chart (pullback p q)) ∧ ∀ G : Chart (pullback p q),
    ∃ (u : Lift E G (pullback.fst p q)) (v : Lift F G (pullback.snd p q)),
      ∀ P, subst122 u.code (subst122 a.code P) -
        subst122 v.code (subst122 b.code P) ∈ RingHom.ker G.eval

private theorem diffKer {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (x y : R) (h : f x = f y) : x - y ∈ RingHom.ker f := by
  exact RingHom.mem_ker.mpr ((RingHom.map_sub f x y).trans (sub_eq_zero.mpr h))

theorem compatible {D : Chart X} {E : Chart Y} {F : Chart Z}
    {p : Y ⟶ X} {q : Z ⟶ X} (a : Lift D E p) (b : Lift D F q) : Compatible a b := by
  refine ⟨chartAlong E (pullback.fst p q),?_⟩
  intro G
  obtain ⟨u⟩ := liftOf E G (pullback.fst p q)
  obtain ⟨v⟩ := liftOf F G (pullback.snd p q)
  refine ⟨u,v,fun P => ?_⟩
  refine diffKer G.eval (subst122 u.code (subst122 a.code P))
    (subst122 v.code (subst122 b.code P)) ?_
  rw [u.acts,v.acts,a.acts,b.acts]
  have h : p.appTop ≫ (pullback.fst p q).appTop =
      q.appTop ≫ (pullback.snd p q).appTop := by
    simpa only [Scheme.Hom.comp_appTop] using
      congrArg (fun f : pullback p q ⟶ X => f.appTop)
        (pullback.condition (f := p) (g := q))
  exact congrArg (fun f : Γ(X, ⊤) ⟶ Γ(pullback p q, ⊤) => f.hom (D.eval P)) h

theorem recovery122 (A : AbelianVariety ℚ) {m : ℕ} (x : Fin m → A.points) :
    ∃ U : Scheme.OpenCover.{0,0} A.variety.left, Finite U.I₀ ∧
    ∃ (D : ∀ i, Chart (U.X i)) (E : ∀ i j, Chart (pullback (U.f i) (U.f j))),
      (∀ i, FiniteChart (D i)) ∧ (∀ i j, FiniteChart (E i j)) ∧
      ∃ (l : ∀ i j, Lift (D i) (E i j) (pullback.fst (U.f i) (U.f j)))
        (r : ∀ i j, Lift (D j) (E i j) (pullback.snd (U.f i) (U.f j))),
        ∀ i j k, Compatible (r i j) (l j k) := by
  obtain ⟨U,hU,hD,hE,_,_⟩ := actual39_present_operations A x
  choose D d using fun i => chartOf (hD i)
  choose E e using fun i j => chartOf (hE i j)
  exact ⟨U,hU,D,E,d,e,
    fun i j => Classical.choice (liftOf (D i) (E i j) (pullback.fst (U.f i) (U.f j))),
    fun i j => Classical.choice (liftOf (D j) (E i j) (pullback.snd (U.f i) (U.f j))),
    fun _ _ _ => compatible _ _⟩
end
end Q484.Recovery122
