import JPackSevenRingData
open Q484.Main
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {O I S : Type} [CommRing O] [CommRing S]

def n7_chart_map (c : O →+* S) (x : I → S) : MvPolynomial I O →+* S :=
  MvPolynomial.eval₂Hom c x

abbrev N7ChartRing (c : O →+* S) (x : I → S) :=
  MvPolynomial I O ⧸ RingHom.ker (n7_chart_map c x)

def n7_chart_inclusion (c : O →+* S) (x : I → S) : N7ChartRing c x →+* S :=
  Ideal.Quotient.lift _ (n7_chart_map c x) (fun _ h => h)

theorem n7_chart_coefficient (c : O →+* S) (x : I → S) (b : O) :
    n7_chart_inclusion c x (algebraMap O (N7ChartRing c x) b) = c b := by
  change n7_chart_map c x (MvPolynomial.C b) = c b
  simp [n7_chart_map]

theorem n7_chart_coordinate (c : O →+* S) (x : I → S) (i : I) :
    n7_chart_inclusion c x
      (Ideal.Quotient.mk (RingHom.ker (n7_chart_map c x)) (MvPolynomial.X i)) = x i := by
  change n7_chart_map c x (MvPolynomial.X i) = x i
  simp [n7_chart_map]

private theorem n7_ker_injective {B T : Type} [CommRing B] [CommRing T] (f : B →+* T) :
    Function.Injective (Ideal.Quotient.lift (RingHom.ker f) f (fun _ h => h)) := by
  intro a b h
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
  change f u = f v at h
  apply Ideal.Quotient.eq.mpr
  change f (u - v) = 0
  exact (map_sub f u v).trans (sub_eq_zero.mpr h)

theorem n7_chart_injective (c : O →+* S) (x : I → S) :
    Function.Injective (n7_chart_inclusion c x) :=
  n7_ker_injective (n7_chart_map c x)

theorem n7_chart_noetherian [IsDedekindDomain O] [Fintype I] (c : O →+* S) (x : I → S) :
    IsNoetherianRing (N7ChartRing c x) := by
  unfold N7ChartRing
  infer_instance

end
end Q484.PackSeven
