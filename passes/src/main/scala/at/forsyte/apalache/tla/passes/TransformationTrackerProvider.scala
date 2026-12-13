package at.forsyte.apalache.tla.passes

import at.forsyte.apalache.tla.lir.storage.ChangeListener
import at.forsyte.apalache.tla.lir.transformations.TransformationTracker
import at.forsyte.apalache.tla.lir.transformations.impl.TrackerWithListeners
import at.forsyte.apalache.tla.typecheck.integration.TypeWatchdogTransformationListener
import com.google.inject.{Inject, Provider, Singleton}

/**
 * A factory that creates a singleton transformation tracker. The reason for having this factory is that we have to pass
 * a list of transformation listeners to the tracker, while the listeners are injected by Guice.
 *
 * @param changeListener
 *   a listener that records which expression was transformed into which expression
 * @author
 *   Igor Konnov
 */
@Singleton
class TransformationTrackerProvider @Inject() (changeListener: ChangeListener) extends Provider[TransformationTracker] {

  private val tracker =
    TrackerWithListeners(new TypeWatchdogTransformationListener(), changeListener)

  override def get(): TransformationTracker = {
    tracker
  }
}
