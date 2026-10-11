import RequestProject.Faltings.Calculus.ForwardGenericDisjointCartierSupport

/-!
# Actual generic-fibre disjointness -> nonzero scalar -> finite intersection
Only original scheme geometry and existing Mathlib finite morphism /
Dedekind factors. Focused compiler and kernel checks still pending.
-/

#check ArithCoh.Faltings.Calculus.originalCartierMeetingGenericDisjoint
#check ArithCoh.Faltings.Calculus.originalCartierMeeting_exists_badBaseScalar
#check ArithCoh.Faltings.Calculus.originalCartierMeeting_finite_of_genericDisjoint
#check ArithCoh.Faltings.Calculus.originalCartierMeeting_image_finite_of_genericDisjoint
#check ArithCoh.Faltings.Calculus.originalCartierMeeting_support_of_genericDisjoint
#check ArithCoh.Faltings.Calculus.originalCartierMeeting_support_of_genericDisjoint_coe

#print axioms ArithCoh.Faltings.Calculus.originalCartierMeeting_exists_badBaseScalar
#print axioms ArithCoh.Faltings.Calculus.originalCartierMeeting_finite_of_genericDisjoint
#print axioms ArithCoh.Faltings.Calculus.originalCartierMeeting_support_of_genericDisjoint_coe
