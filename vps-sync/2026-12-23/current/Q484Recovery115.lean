import Q484.Boundary25.Flux
namespace Q484.Spectral

/- ATG 0a7d702ba75d lines 753–754, 879–894, 1075–1108.
5.8 supplies a modular flat in dimension two. The ordinary tests for V
are over ℂ, at every nonexpansive image into a complete ordinary target.
7.1 fixes the terminal set and central walls. Each scale uses positive
dimensions with total log₂ dimension at most C*N, chamberwise constant
input ranges and bijective projection of the nonzero ternary support.
The circular integral uses half arc length, so the integrated support
function of a segment equals its length, and for polygons half perimeter.
Only the second error condition of 6.1 enters 7.1, with D=2, integral
2^h E, entrywise bound 2^(-rate*N), and 2^ceil(rate*N) divisibility.
The logarithmic denominator penalty is o(N). No separate invocation
of 6.1 on the boundary tensor. The explicit external plane interface
retains target correspondence and the measure normalization. -/
theorem n50_recovery115_plane (ref : ATG58Boundary71Plane25) :
    sjATG71N7 n6CompleteTargets :=
  sjATG71_of_plane25 ref
end Q484.Spectral
