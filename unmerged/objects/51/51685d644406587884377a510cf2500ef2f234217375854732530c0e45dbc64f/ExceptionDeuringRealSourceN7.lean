import Q484.Crystal.ExceptionDeuringRealOpenedN7
import Q484.Crystal.ExceptionDeuringSourceCoordinatesN7
import Q484.Crystal.ExceptionDeuringAffineRealN7
import Q484.Crystal.ExceptionDeuringCrossMapsN7
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve.Affine R)
local notation "G" => (W.map (algebraMap R K))
local notation "M" => WeierstrassCurve.Affine.FunctionField (W.map (algebraMap R K))
local notation "X₀" => traceGenericX G
local notation "Y₀" => traceGenericY G

variable (Z : WeierstrassCurve.Affine R)
local notation "N" => WeierstrassCurve.Affine.FunctionField (Z.map (algebraMap R K))
local notation "X₂" => traceGenericX (Z.map (algebraMap R K))
local notation "Y₂" => traceGenericY (Z.map (algebraMap R K))

theorem firstDeuringRealSourceN7 (hy : Y₀ ≠ 0) (hy₂ : Y₂ ≠ 0) (m : N →ₐ[K] M)
    {d₀ e₀ b₀ : M} {n : ℕ}
    (given : TransportReferenceIntegral R X₀ Y₀ (m X₂) (m Y₂) d₀ e₀ b₀ n) :
    let A := Algebra.adjoin R ({X₀,Y₀} : Set M)
    let S := Algebra.adjoin R ({X₀/Y₀,Y₀⁻¹} : Set M)
    ∃ (i : W.CoordinateRing →ₐ[R] M) (g : pdInfinityRing W →ₐ[R] M)
      (f : pdAffineIntersection W →ₐ[R] M),
      Function.Injective i ∧ Function.Injective g ∧ Function.Injective f ∧
      (∀ x, f (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = i x) ∧
      (∀ x, f (algebraMap (pdInfinityRing W) (pdAffineIntersection W) x) = g x) ∧
      i (traceFrobX W) = X₀ ∧ i (traceFrobY W) = Y₀ ∧
      g (traceFrobT W) = X₀/Y₀ ∧ g (traceFrobZ W) = Y₀⁻¹ ∧ i.range = A ∧ g.range = S ∧
    ∃ (B : pdInfinityRing W) (E D : W.CoordinateRing),
      g B = b₀ ∧ i E = e₀ ∧ i D = d₀ ∧
      IsCoprime (traceFrobZ W) B ∧ IsCoprime (traceFrobY W * E) D ∧
      traceTransportOverlapMap W B =
        (algebraMap W.CoordinateRing (pdAffineIntersection W) E)^3 *
          traceTransportOverlapMap W (traceFrobZ W)^n ∧
    ∀ result : Prop, (∀ {V J U H : Type} [CommRing V] [CommRing J] [CommRing U] [CommRing H]
   [Algebra R V] [Algebra R J] [Algebra R U] [Algebra R H]
   [Algebra W.CoordinateRing J] [Algebra (pdInfinityRing W) J] [Algebra V J]
   [Algebra (pdAffineIntersection W) J] [Algebra (pdInfinityRing W) V]
   [IsScalarTower R V J] [IsScalarTower R W.CoordinateRing J] [IsScalarTower R (pdInfinityRing W) J] [IsScalarTower R (pdAffineIntersection W) J] [IsScalarTower R (pdInfinityRing W) V]
   [IsScalarTower W.CoordinateRing (pdAffineIntersection W) J]
   [IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) J] [IsScalarTower (pdInfinityRing W) V J]
   [Algebra V H] [Algebra W.CoordinateRing H] [Algebra U H] [Algebra J H] [Algebra W.CoordinateRing U]
   [IsScalarTower R V H] [IsScalarTower R W.CoordinateRing H] [IsScalarTower R U H]
   [IsScalarTower R J H] [IsScalarTower R W.CoordinateRing U]
   [IsScalarTower V J H] [IsScalarTower W.CoordinateRing J H] [IsScalarTower W.CoordinateRing U H]
   [IsLocalization.Away (traceFrobZ W * B) J] [IsLocalization.Away (algebraMap (pdInfinityRing W) V (traceFrobZ W)) J] [IsLocalization.Away (traceFrobY W * E) J] [IsLocalization.Away (algebraMap W.CoordinateRing U (traceFrobY W * E)) H] [IsLocalization.Away B V] [IsLocalization.Away D U] [IsLocalization.Away ((traceFrobY W * E)*D) H]
      (a : Z.CoordinateRing →ₐ[R] U) (b : pdInfinityRing Z →ₐ[R] V)
      (h : pdAffineIntersection Z →ₐ[R] H)
      (ha : ∀ x, h (algebraMap Z.CoordinateRing (pdAffineIntersection Z) x) = algebraMap U H (a x))
      (hb : ∀ y, h (algebraMap (pdInfinityRing Z) (pdAffineIntersection Z) y) = algebraMap V H (b y))
      (j : U →ₐ[R] M), Function.Injective j →
      (∀ x, j (a x) = m (algebraMap (Z.map (algebraMap R K)).CoordinateRing N
        ((traceCurveExtension Z K).affine x))) →
      (∀ x, j (algebraMap W.CoordinateRing U x) =
        algebraMap (W.map (algebraMap R K)).CoordinateRing M ((traceCurveExtension W K).affine x)) →
      (∀ {L : Type} [Field L] [Algebra R L] (v : A →ₐ[R] L)
        (d : A), d.val = d₀ → v d ≠ 0 →
        ∃ s : U →+* L,
          (∀ x (r : A), j (algebraMap W.CoordinateRing U x) = r.val →
            s (algebraMap W.CoordinateRing U x) = v r) ∧
          (∀ x y : A, X₀ = x.val → Y₀ = y.val →
            ∀ p : MvPolynomial (Fin 2) R,
            s (MvPolynomial.eval₂Hom (algebraMap R U)
              ![algebraMap W.CoordinateRing U (traceFrobX W),
                algebraMap W.CoordinateRing U (traceFrobY W)] p) =
            MvPolynomial.eval₂Hom (algebraMap R L) ![v x,v y] p) ∧
          ∀ (w : Fin 2 → L) (den num : Fin 2 → A),
          (∀ l, v (den l) ≠ 0) →
          (den 0).val * m X₂ = (num 0).val →
          (den 1).val * m Y₂ = (num 1).val →
          (∀ l, v (den l) * w l = v (num l)) →
          s (a (traceFrobX Z)) = w 0 ∧ s (a (traceFrobY Z)) = w 1) → result) → result := by
  intro A S
  obtain ⟨i,g,f,hi,hg,hf,ia,ib,hx,hy',ht,hz,ri,rg,B,E,D,hB,hE,hD,cp,cd,ov,maps⟩ :=
    firstDeuringRealOpenedN7 (K:=K) W Z hy hy₂ m given
  refine ⟨i,g,f,hi,hg,hf,ia,ib,hx,hy',ht,hz,ri,rg,B,E,D,hB,hE,hD,cp,cd,ov,?_⟩
  intro result use
  apply maps result
  intro V J U H
  intros
  rename_i a b h ha hb j inj hjf hj read
  refine use (V:=V) (J:=J) (U:=U) (H:=H) a b h ha hb j inj hjf hj ?_
  intro L _ _ v d hd nz
  obtain ⟨jx,jy⟩ := firstDeuringSourceCoordinatesN7 (K:=K) W j hj
  let u := IsScalarTower.toAlgHom R W.CoordinateRing U
  have eq : j.comp u = i :=
    trace_transport_u_ext W _ _ (jx.trans hx.symm) (jy.trans hy'.symm)
  have mem : ∀ x, j (u x) ∈ A := by
    intro x
    rw [← (show i.range = A from ri)]
    exact ⟨x,(DFunLike.congr_fun eq x).symm⟩
  let e : W.CoordinateRing →ₐ[R] A := (j.comp u).codRestrict A mem
  let r := v.comp e
  have ed : e D = d := Subtype.ext ((DFunLike.congr_fun eq D).trans (hD.trans hd.symm))
  have rd : IsUnit (r D) := by
    change IsUnit (v (e D))
    rw [ed]
    exact isUnit_iff_ne_zero.mpr nz
  have units : ∀ t : Submonoid.powers D, IsUnit (r.toRingHom t.val) := by
    rintro ⟨t,n,rfl⟩
    change IsUnit (r (D ^ n))
    rw [map_pow]
    exact rd.pow n
  let s : U →+* L := IsLocalization.lift units
  have sr (x : W.CoordinateRing) : s (algebraMap W.CoordinateRing U x) = r x :=
    IsLocalization.lift_eq units x
  have rep (x : W.CoordinateRing) (z : A) (hz' : j (algebraMap W.CoordinateRing U x) = z.val) :
      s (algebraMap W.CoordinateRing U x) = v z := by
    rw [sr]
    exact congrArg v (show e x = z from Subtype.ext hz')
  have sc (o : R) : s (algebraMap W.CoordinateRing U (algebraMap R W.CoordinateRing o)) =
      algebraMap R L o := (sr _).trans (r.commutes o)
  have sx (z : A) (h' : X₀ = z.val) := rep _ z (jx.trans h')
  have sy (z : A) (h' : Y₀ = z.val) := rep _ z (jy.trans h')
  refine ⟨s,rep,?_,?_⟩
  · intro x y ex ey p
    have coeff (o : R) : s (algebraMap R U o) = algebraMap R L o :=
      (congrArg s (u.commutes o).symm).trans (sc o)
    have vars (l : Fin 2) :
        s (![algebraMap W.CoordinateRing U (traceFrobX W),
          algebraMap W.CoordinateRing U (traceFrobY W)] l) = ![v x,v y] l := by
      fin_cases l
      · exact sx x ex
      · exact sy y ey
    induction p using MvPolynomial.induction_on with
    | C o => simp only [MvPolynomial.eval₂Hom_C, coeff]
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p l hp => simp only [map_mul,MvPolynomial.eval₂Hom_X',hp,vars]
  · intro w den num unit gx gy special
    exact read v s (RingHom.id L) (RingHom.id L) sc sx sy w den num unit gx gy special

#print axioms firstDeuringRealSourceN7
end Q484.Crystal.NeroFirstCopy
