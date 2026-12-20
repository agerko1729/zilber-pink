import ZilberPink.TotalFamilyPacket
import ZilberPink.RealizedFamilyPacket
import ZilberPink.NFMonodromy

/-! Every full-monodromy variation on a punctured line admits a
joint local total family. This includes the moving adjoint system. -/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Set Filter Function Matrix Coordinates PlaneVariation LogDegree PlaneFlag PathCover FrameTuple FreeCoordinates
open ArithmeticKernel RealizedFamily BoundaryFamily TotalFamily
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {V : Variation (AffineLine.model P) r} {x : punctured P}
    {k : ℕ} {z : AffineLine.Space P}

def HasTotalChart (V : Variation (AffineLine.model P) r) (x : punctured P) {k : ℕ} (y : Vec k) :=
  ∃ (d : Fin r → ℤ) (W : Space d P.card) (Q B : PolMat r) (e b : ℕ) (L N : Mat r) (n : ℕ)
    (D : Specialization.Chart (pack (allData W (numbered P) b Q B y) L) n)
    (S : Set (Path x x)) (_ : Fintype S)
    (H : HodgeChart D (primary d P.card b k) (universalQ d P.card b k) (universalB d P.card b k)
      (polesOf d P.card b k) e V x N S), H.HasTotalSlice

theorem exists_total_chart (hv : NoHighFixed V.endomorphisms (AffineLine.of x.val x.property))
    (hx : IsAlgebraic ℚ x.val) (y : Vec k) : HasTotalChart V x y := by
  obtain ⟨d,W,Q,B,e,b,L,N,n,C,S,I,H⟩ := exists_hodge_chart V x hx y
  letI := I
  exact ⟨d,W,Q,B,e,b,L,N,n,C,S,I,H,H.total_slice hv⟩

theorem exists_total_chart_of_full (hv : V.FullMonodromyLie (AffineLine.smooth P) z)
    (hx : IsAlgebraic ℚ x.val) (y : Vec k) : HasTotalChart V x y :=
  exists_total_chart (noHighFixed_of_full rfl hv.endomorphisms _) hx y

theorem exists_total_chart_of_irreducible
    (hv : Scott.Irreducible (V.piMatrices ((AffineLine.model P).point (AffineLine.of x.val x.property))))
    (hx : IsAlgebraic ℚ x.val) (y : Vec k) : HasTotalChart V x y :=
  exists_total_chart (noHighFixed_of_irreducible hv) hx y

theorem moving_total_chart (D : V.MonodromySplit (AffineLine.smooth P) z)
    (hx : IsAlgebraic ℚ x.val) (y : Vec k) : HasTotalChart D.moving.variation x y :=
  exists_total_chart_of_full D.fullLie hx y

theorem exists_moving_total_chart (V : Variation (AffineLine.model P) r) (z : AffineLine.Space P)
    (hx : IsAlgebraic ℚ x.val) (y : Vec k) :
    ∃ D : V.MonodromySplit (AffineLine.smooth P) z, HasTotalChart D.moving.variation x y := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth (AffineLine.smooth P) z
  exact ⟨D,moving_total_chart D hx y⟩

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
