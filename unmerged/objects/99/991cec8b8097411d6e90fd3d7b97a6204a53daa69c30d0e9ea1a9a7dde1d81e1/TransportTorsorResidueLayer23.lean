import Q484.CrystalFull.TransportFractionLift23
import Q484.CrystalFull.TransportTorsorCommonLift22
import Q484.CrystalFull.TransportTorsorFamily22
namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial
set_option backward.isDefEq.respectTransparency true
universe u
set_option maxHeartbeats 9000000
def transportResidueFraction23 {R U V B : Type u} [CommRing R] [CommRing U]
    [CommRing V] [CommRing B] [Algebra R U] [Algebra R V] [Algebra R B]
    (I : Ideal R) (q : ℕ) (s t : Fin 2 → U) (s' : Fin 2 → V) (x y : B)
    (L : B →ₐ[R] V ⧸ I.map (algebraMap R V)) : Prop :=
  ∃ P D P' D' : Fin 2 → MvPolynomial (Fin 2) R,
    (∀ i j, (P' i).coeff j - ((P i).coeff j)^q ∈ I) ∧
    (∀ i j, (D' i).coeff j - ((D i).coeff j)^q ∈ I) ∧
    (∀ i, t i * eval₂ (algebraMap R U) s (D i) = eval₂ (algebraMap R U) s (P i)) ∧
    (∀ i, ![L x,L y] i * Ideal.Quotient.mk (I.map (algebraMap R V))
      (eval₂ (algebraMap R V) s' (D' i)) =
      Ideal.Quotient.mk (I.map (algebraMap R V)) (eval₂ (algebraMap R V) s' (P' i))) ∧
    (∀ i, IsUnit (eval₂ (algebraMap R U) s (D i)))

open Filter IsLocalRing
theorem torsorResidueLayer23 {p r d : ℕ} [Fact p.Prime]
    {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {O k : Type*} [CommRing O] [Field k] [Finite k]
    {ι : Type*} [Finite ι] (π : O →+* k)
    (ker : RingHom.ker π = Ideal.span {(p:O)}) (card : Nat.card k = p^d)
    (dvd : d ∣ r) (hq : 1 < p^r) (f : O →+* traceTransportBall K)
    (u : ι → Fin 4 → MvPolynomial (Fin 2) (traceTransportBall K))
    (v : Fin 4 → MvPolynomial (Fin 2) O)
    (h : ∀ a i, MvPolynomial.map (residue (traceTransportBall K)) (u a i) =
      MvPolynomial.map (residue (traceTransportBall K)) (MvPolynomial.map f (v i))) 
    : ∀ᶠ m : ℕ in atTop, ∀ {R : Type u} [CommRing R] {I : Ideal R} {g : DividedPowers I}
    {W W₀ : WeierstrassCurve.Affine R} [W.IsElliptic] [W₀.IsElliptic]
    {n : ℕ} (ρ : traceTransportBall K →+* R)
    (hm : I = Ideal.span {(p:R)}) (hn : (p : R)^n = 0)
   {V JW U S : Type u} [CommRing V] [CommRing JW]
  [CommRing U] [CommRing S]
  [Algebra R V] [Algebra R JW]
  [Algebra R U] [Algebra R S]
  [Algebra W₀.CoordinateRing JW] [Algebra (pdInfinityRing W₀) JW] [Algebra V JW] [Algebra (pdAffineIntersection W₀) JW] [Algebra (pdInfinityRing W₀) V]
  [IsScalarTower R W₀.CoordinateRing JW] [IsScalarTower R (pdInfinityRing W₀) JW] [IsScalarTower R V JW]
  [IsScalarTower R (pdAffineIntersection W₀) JW] [IsScalarTower R (pdInfinityRing W₀) V]
  [IsScalarTower W₀.CoordinateRing (pdAffineIntersection W₀) JW] [IsScalarTower (pdInfinityRing W₀) (pdAffineIntersection W₀) JW] [IsScalarTower (pdInfinityRing W₀) V JW]
  [Algebra V S] [Algebra W₀.CoordinateRing S] [Algebra U S] [Algebra JW S] [Algebra W₀.CoordinateRing U]
  [IsScalarTower R V S] [IsScalarTower R W₀.CoordinateRing S] [IsScalarTower R U S]
  [IsScalarTower R JW S] [IsScalarTower R W₀.CoordinateRing U]
  [IsScalarTower V JW S] [IsScalarTower W₀.CoordinateRing JW S] [IsScalarTower W₀.CoordinateRing U S]
  (aW bW : (pdInfinityRing W₀)) (cW dW : W₀.CoordinateRing)
  [IsLocalization.Away aW (pdAffineIntersection W₀)] [IsLocalization.Away bW V]
  [IsLocalization.Away (aW*bW) JW] [IsLocalization.Away (algebraMap (pdInfinityRing W₀) V aW) JW]
  [IsLocalization.Away cW JW] [IsLocalization.Away dW U]
  [IsLocalization.Away (cW*dW) S] [IsLocalization.Away (algebraMap W₀.CoordinateRing U cW) S]
    (habW : IsCoprime aW bW) (hcdW : IsCoprime cW dW)
    (L : W.CoordinateRing →ₐ[R] U ⧸ I.map (algebraMap R U))
    (H : pdInfinityRing W →ₐ[R] V ⧸ I.map (algebraMap R V))
    (hcw : let x := fun v => torsorResidue22 R I U S (L v)
           let t := fun v => torsorResidue22 R I V S (H v)
           t (traceFrobT W) = x (traceFrobX W) * t (traceFrobZ W) ∧
           x (traceFrobY W) * t (traceFrobZ W) = 1),
    ∃ (wl : W.CoordinateRing →ₐ[R] U) (wr : pdInfinityRing W →ₐ[R] V),
    (Ideal.Quotient.mkₐ R _).comp wl = L ∧ (Ideal.Quotient.mkₐ R _).comp wr = H ∧
    ∃ D₂ : Matrix (Fin 2) (Fin 2) R, ∀
    (idx : ι) (A A₀ : WeierstrassCurve.Affine R) [A.IsElliptic] [A₀.IsElliptic]
    (P : TraceFrobAction g (p^n) A W (p^(r*m))) (P₀ : TraceFrobAction g (p^n) A₀ W₀ (p^(r*m)))
    (D₁ : Matrix (Fin 2) (Fin 2) R)
   {Y JA X Z : Type u} [CommRing Y] [CommRing JA]
  [CommRing X] [CommRing Z]
  [Algebra R Y] [Algebra R JA]
  [Algebra R X] [Algebra R Z]
  [Algebra A₀.CoordinateRing JA] [Algebra (pdInfinityRing A₀) JA] [Algebra Y JA] [Algebra (pdAffineIntersection A₀) JA] [Algebra (pdInfinityRing A₀) Y]
  [IsScalarTower R A₀.CoordinateRing JA] [IsScalarTower R (pdInfinityRing A₀) JA] [IsScalarTower R Y JA]
  [IsScalarTower R (pdAffineIntersection A₀) JA] [IsScalarTower R (pdInfinityRing A₀) Y]
  [IsScalarTower A₀.CoordinateRing (pdAffineIntersection A₀) JA] [IsScalarTower (pdInfinityRing A₀) (pdAffineIntersection A₀) JA] [IsScalarTower (pdInfinityRing A₀) Y JA]
  [Algebra Y Z] [Algebra A₀.CoordinateRing Z] [Algebra X Z] [Algebra JA Z] [Algebra A₀.CoordinateRing X]
  [IsScalarTower R Y Z] [IsScalarTower R A₀.CoordinateRing Z] [IsScalarTower R X Z]
  [IsScalarTower R JA Z] [IsScalarTower R A₀.CoordinateRing X]
  [IsScalarTower Y JA Z] [IsScalarTower A₀.CoordinateRing JA Z] [IsScalarTower A₀.CoordinateRing X Z]
  (aA bA : (pdInfinityRing A₀)) (cA dA : A₀.CoordinateRing)
  [IsLocalization.Away aA (pdAffineIntersection A₀)] [IsLocalization.Away bA Y]
  [IsLocalization.Away (aA*bA) JA] [IsLocalization.Away (algebraMap (pdInfinityRing A₀) Y aA) JA]
  [IsLocalization.Away cA JA] [IsLocalization.Away dA X]
  [IsLocalization.Away (cA*dA) Z] [IsLocalization.Away (algebraMap A₀.CoordinateRing X cA) Z]
    (habA : IsCoprime aA bA) (hcdA : IsCoprime cA dA)
    (al : A.CoordinateRing →ₐ[R] X) (ar : pdInfinityRing A →ₐ[R] Y)
    (ah : pdAffineIntersection A →ₐ[R] Z)
    (au : ∀ x, ah (algebraMap A.CoordinateRing (pdAffineIntersection A) x) = algebraMap X Z (al x))
    (av : ∀ x, ah (algebraMap (pdInfinityRing A) (pdAffineIntersection A) x) = algebraMap Y Z (ar x))
    (haA : eval₂ (algebraMap R (pdInfinityRing A₀)) ![traceFrobT A₀,traceFrobZ A₀] (MvPolynomial.map ρ (u idx 0)) = aA)
    (haW : eval₂ (algebraMap R (pdInfinityRing W₀)) ![traceFrobT W₀,traceFrobZ W₀] (MvPolynomial.map ρ (MvPolynomial.map f (v 0))) = aW)
    (hbA : eval₂ (algebraMap R (pdInfinityRing A₀)) ![traceFrobT A₀,traceFrobZ A₀] (MvPolynomial.map ρ (u idx 1)) = bA)
    (hbW : eval₂ (algebraMap R (pdInfinityRing W₀)) ![traceFrobT W₀,traceFrobZ W₀] (MvPolynomial.map ρ (MvPolynomial.map f (v 1))) = bW)
    (hcA : eval₂ (algebraMap R A₀.CoordinateRing) ![traceFrobX A₀,traceFrobY A₀] (MvPolynomial.map ρ (u idx 2)) = cA)
    (hcW : eval₂ (algebraMap R W₀.CoordinateRing) ![traceFrobX W₀,traceFrobY W₀] (MvPolynomial.map ρ (MvPolynomial.map f (v 2))) = cW)
    (hdA : eval₂ (algebraMap R A₀.CoordinateRing) ![traceFrobX A₀,traceFrobY A₀] (MvPolynomial.map ρ (u idx 3)) = dA)
    (hdW : eval₂ (algebraMap R W₀.CoordinateRing) ![traceFrobX W₀,traceFrobY W₀] (MvPolynomial.map ρ (MvPolynomial.map f (v 3))) = dW)
    (mata : transportLiftMatrix (traceTransportBasis A).equiv ((traceTransportBasis A₀).equiv.trans (transportDoubleRefine R A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀) Y JA X Z aA bA cA dA habA hcdA))
      ((transportPureCover al ar ah au av).homologyMap PUnit.unit PUnit.unit) = D₁)
    (left : transportResidueFraction23 I (p^(r*m))
      ![algebraMap A₀.CoordinateRing X (traceFrobX A₀),algebraMap A₀.CoordinateRing X (traceFrobY A₀)] ![al (traceFrobX A),al (traceFrobY A)]
      ![algebraMap W₀.CoordinateRing U (traceFrobX W₀),algebraMap W₀.CoordinateRing U (traceFrobY W₀)] (traceFrobX W) (traceFrobY W) L)
    (right : transportResidueFraction23 I (p^(r*m))
      ![algebraMap (pdInfinityRing A₀) Y (traceFrobT A₀),algebraMap (pdInfinityRing A₀) Y (traceFrobZ A₀)] ![ar (traceFrobT A),ar (traceFrobZ A)]
      ![algebraMap (pdInfinityRing W₀) V (traceFrobT W₀),algebraMap (pdInfinityRing W₀) V (traceFrobZ W₀)] (traceFrobT W) (traceFrobZ W) H)
    , P.matrix * D₁ = D₂ * P₀.matrix := by
  filter_upwards [transport_fixed_open_family22.{u} π ker card dvd hq f u v h] with m hg
  intro R _ I g W W₀ _ _ n ρ hm hn V JW U S
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro aW bW cW dW _ _ _ _ _ _ _ _ habW hcdW L H hcw
  have hp : (p:R) ∈ I := by rw [hm]; exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨wl,wr,hl,hr,D₂,act⟩ := torsorCommonLift22 (JW:=JW) (S:=S) (g:=g)
    (r:=r*m) hm hn aW bW cW dW habW hcdW L H hcw
  refine ⟨wl,wr,hl,hr,D₂,?_⟩
  intro idx A A₀ _ _ P P₀ D₁
  intro Y JA X Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ aA bA cA dA _ _ _ _ _ _ _ _ habA hcdA al ar ah au av
  intro haA haW hbA hbW hcA hcW hdA hdW mata left right
  have coeff := hg ρ I hp idx
  refine act A A₀ P P₀ D₁ (JA:=JA) aA bA cA dA habA hcdA al ar ah au av
    _ _ (coeff 0) haA haW _ _ (coeff 1) hbA hbW
    _ _ (coeff 2) hcA hcW _ _ (coeff 3) hdA hdW mata ?_ ?_
  · obtain ⟨pl,dl,pl',dl',hp',hd',hu,hv,unit⟩ := left
    exact transportFractionLift23 _ _ _ _ _ L pl dl pl' dl' hp' hd' hu hv unit wl hl
  · obtain ⟨pr,dr,pr',dr',hp',hd',hu,hv,unit⟩ := right
    exact transportFractionLift23 _ _ _ _ _ H pr dr pr' dr' hp' hd' hu hv unit wr hr
#print axioms torsorResidueLayer23
end Q484.CrystalFull

