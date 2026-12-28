module

public import PeriodicStars.Generic
public import PeriodicStars.Enumeration

/- Local geometry of the periodic averaging argument, in
   Pessimal.Averaging.H7.

   exists_tri constructs one perturbation of the paraboloid whose
   excesses are translation invariant. The wide-period hypothesis makes
   the orbit labels distinct within each radius-four patch. Only finitely
   many strict conditions need to be met.

   Triangulation.face turns a lower facet of such a patch into a genuine
   global empty-circle face via saturation. Triangulation.angle_sum sums
   the angles of the whole star at any center. No general position of
   the centers is assumed. The supporting planes exclude an intervening
   outgoing ray in any facet's closed sector, which leaves one full turn
   when the angular differences telescope.

   Triangulation.Enumeration.starSum gives the same identity for the
   corners of the periodic mesh with a fixed orbit label. -/
